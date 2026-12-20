#!/usr/bin/env python3

import requests
import json
import os
import re
import gspread
import ssl
import urllib3
import time
import io
import hashlib
import subprocess
import sys
import traceback
from datetime import datetime, timedelta
from typing import List, Dict, Optional
from bs4 import BeautifulSoup
from google.auth.exceptions import RefreshError
from google.oauth2.service_account import Credentials
from googleapiclient.discovery import build
from googleapiclient.errors import HttpError
import pandas as pd
from playwright.sync_api import sync_playwright

# Disable SSL warnings and verification globally
urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)
ssl._create_default_https_context = ssl._create_unverified_context

class _TeeStream:
    """Mirror everything written to a stream into an in-memory buffer (for failure emails)"""
    def __init__(self, stream, buffer):
        self._stream, self._buffer = stream, buffer

    def write(self, data):
        self._buffer.write(data)
        return self._stream.write(data)

    def flush(self):
        self._stream.flush()

    def __getattr__(self, name):
        return getattr(self._stream, name)


_LOG_BUFFER = io.StringIO()
_NOISE_LOG = re.compile(r"^(Clicking 'Load more'|Extracted \d+ smallcases|Waiting \d+ seconds|Record \d+:)")


def relevant_log(max_lines: int = 150, max_chars: int = 30000) -> str:
    """Condense the captured run log: drop repetitive lines, collapse duplicates, keep the tail"""
    kept, omitted, previous = [], 0, None
    for line in _LOG_BUFFER.getvalue().splitlines():
        if not line.strip() or _NOISE_LOG.match(line) or line == previous:
            omitted += 1
        else:
            kept.append(line)
        previous = line
    kept = kept[-max_lines:]
    text = "\n".join(kept)[-max_chars:]
    if omitted:
        text += f"\n\n({omitted} repetitive/blank log lines omitted)"
    return text


def send_failure_email_from_config(config_file: str, subject: str, body: str) -> bool:
    """Send a failure email using only config.json (works even if tracker initialisation failed)"""
    try:
        with open(config_file, 'r') as f:
            email_cfg = json.load(f)['email']
        subprocess.run(
            ["mailx", "-s", subject, "-r", email_cfg['sender_email'], *email_cfg['recipient_emails']],
            input=body, text=True, capture_output=True, check=True
        )
        print("Failure email sent via mailx")
        return True
    except Exception as e:
        print(f"Could not send failure email: {e}")
        return False


class SmallcaseEmailTracker:
    def __init__(self, data_file: str = "last_top_smallcase.json", config_file: str = "config.json"):
        self.url = "https://www.smallcase.com/explore/smallcases?filters.LOWEST_SUBSCRIPTION_PRICE_FILTER=ALL&filters.SC_SUBSCRIPTION_TYPE_FILTER=ALL&filters.TEMP_OTHER_FILTER[]=INCLUDE_NEW_SMALLCASES&sortBy=RECENTLY_REBALANCED_SORT"
        # Store data file in the same directory as the script
        script_dir = os.path.dirname(os.path.abspath(__file__))
        self.data_file = os.path.join(script_dir, data_file)
        self.config_file = os.path.join(script_dir, config_file)

        # Load configuration from config.json
        self.config = self.load_config()

        self.session = requests.Session()
        self.session.headers.update({
            'User-Agent': 'Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/91.0.4472.124 Safari/537.36'
        })

        # Input spreadsheet URLs from config
        self.sub_smallcase_list = self.config['google_sheets']['sub_smallcase_list']

        # Output spreadsheet URLs from config
        self.sub_smallcase_stocks = self.config['google_sheets']['sub_smallcase_stocks']

        # Report spreadsheet (cleared and rewritten on every run)
        self.rebalance_report_sheet = self.config['google_sheets'].get(
            'rebalance_report',
            'https://docs.google.com/spreadsheets/d/19a1qHmaq7vHmXIukdUnG3LUaQ_Ws_qa86DgywR3n0tA/edit?usp=sharing')

        # Initialize Google Sheets client
        self.gc = self.initialize_google_sheets()

        # Load the smallcase and advisory data from Google Sheets
        self.smallcase_data, self.advisory_data = self.load_smallcase_data_from_sheets()

        # Email configuration from config
        self.sender_email = self.config['email']['sender_email']
        self.recipient_emails = self.config['email']['recipient_emails']

        # Store aggregated data for Sheet2
        self.aggregated_data = []
        
        # Store sheet metadata to avoid duplicate API calls
        self.sheet_metadata_cache = {}

        # Sheet links the service account cannot open (reported as "No Access")
        self.no_access_links = set()

        # Persistent content-hash cache used for change detection, since Drive API's
        # modifiedTime is blocked by VPC-SC in this environment
        self.content_hash_cache_file = os.path.join(script_dir, "sheet_content_hashes.json")
        self.content_hash_cache = self._load_content_hash_cache()

        # Rate limiting settings
        self.api_call_delay = 2  # seconds between API calls
        self.max_retries = 3
        
        # Load NSE companies lookup data
        self.nse_companies_lookup = self.load_nse_companies_csv()

    def load_config(self) -> dict:
        """Load configuration from config.json file"""
        try:
            if not os.path.exists(self.config_file):
                raise FileNotFoundError(
                    f"Configuration file not found: {self.config_file}\n"
                    f"Please copy config.json.template to config.json and update with your details."
                )

            with open(self.config_file, 'r') as f:
                config = json.load(f)

            # Validate required fields
            required_fields = {
                'google_sheets': ['sub_smallcase_list', 'sub_smallcase_stocks'],
                'email': ['sender_email', 'recipient_emails'],
                'google_service_account': ['type', 'project_id', 'private_key_id', 'private_key',
                                          'client_email', 'client_id', 'auth_uri', 'token_uri',
                                          'auth_provider_x509_cert_url', 'client_x509_cert_url']
            }

            for section, fields in required_fields.items():
                if section not in config:
                    raise ValueError(f"Missing required section '{section}' in config.json")
                for field in fields:
                    if field not in config[section]:
                        raise ValueError(f"Missing required field '{field}' in config.json['{section}']")

            print("Configuration loaded successfully")
            return config

        except Exception as e:
            print(f"Error loading configuration: {e}")
            raise

    def initialize_google_sheets(self):
        """Initialize Google Sheets client"""
        try:
            scope = ['https://spreadsheets.google.com/feeds', 'https://www.googleapis.com/auth/drive']
            creds = Credentials.from_service_account_info(self.config['google_service_account'], scopes=scope)
            gc = gspread.authorize(creds)
            print("Google Sheets client initialized successfully")
            return gc
        except Exception as e:
            print(f"Error initializing Google Sheets client: {e}")
            return None

    def get_input_spreadsheet(self):
        """Get the input spreadsheet"""
        try:
            if not self.gc:
                print("Google Sheets client not initialized")
                return None
            
            spreadsheet = self.gc.open_by_url(self.sub_smallcase_list)
            return spreadsheet
        except Exception as e:
            print(f"Error opening input spreadsheet: {e}")
            return None

    def load_nse_companies_csv(self) -> dict:
        """Load NSE companies CSV file and create lookup dictionary"""
        try:
            script_dir = os.path.dirname(os.path.abspath(__file__))
            csv_file = os.path.join(script_dir, "NSE_Companies.csv")
            
            if not os.path.exists(csv_file):
                print(f"Warning: NSE companies.csv not found at {csv_file}")
                return {}
            
            import csv
            lookup = {}
            
            with open(csv_file, 'r', encoding='utf-8') as file:
                reader = csv.reader(file)
                header = next(reader)  # Skip header row
                
                for row in reader:
                    if len(row) >= 2:
                        company_name = ' '.join(row[0].split()).strip()  # More thorough trimming
                        nse_code = row[1].strip()
                        
                        if company_name and nse_code:
                            # Store both original and cleaned company names as keys (with thorough trimming)
                            lookup[' '.join(company_name.split()).lower()] = nse_code
                            cleaned_name = self.clean_company_name(company_name)
                            lookup[' '.join(cleaned_name.split()).lower()] = nse_code
            
            print(f"Loaded {len(lookup)} NSE company mappings from CSV")
            return lookup
            
        except Exception as e:
            print(f"Error loading NSE companies CSV: {e}")
            return {}

    def clean_company_name(self, name: str) -> str:
        """Remove Ltd variations from company name"""
        if not name:
            return ""
        
        # List of Ltd variations to remove (case insensitive)
        ltd_variations = [
            "Ltd", "LTD", "ltd", " Ltd", " LTD", " ltd",
            "Ltd.", "LTD.", "ltd.", " Ltd.", " LTD.", " ltd.",
            "Limited", "LIMITED", "limited", " Limited", " LIMITED", " limited",
            "Limited.", "LIMITED.", "limited.", " Limited.", " LIMITED.", " limited."
        ]
        
        cleaned = name.strip()
        for variation in ltd_variations:
            if cleaned.endswith(variation):
                cleaned = cleaned[:-len(variation)].strip()
                break
        
        return cleaned

    def standardize_nse_code(self, original_code: str) -> str:
        """Standardize NSE code using CSV lookup"""
        if not self.nse_companies_lookup:
            return original_code
        
        # Function to try lookup with a given name
        def try_lookup(name_to_lookup: str, description: str = "") -> str:
            if not name_to_lookup or not name_to_lookup.strip():
                return ""
                
            # More thorough trimming - remove extra spaces, tabs, newlines
            lookup_key = ' '.join(name_to_lookup.split()).strip().lower()
            if lookup_key in self.nse_companies_lookup:
                standardized = self.nse_companies_lookup[lookup_key]
                desc = f" ({description})" if description else ""
                print(f"  📋 Lookup{desc}: '{name_to_lookup}' → '{standardized}'")
                return standardized
            return ""
        
        # Try to lookup the original_code (could be company name or NSE code)
        if original_code and original_code.strip() and original_code.lower() != 'nan':
            # Try original code as-is
            result = try_lookup(original_code, "original")
            if result:
                return result
                
            # Try cleaned original code (remove Ltd variations)
            cleaned_original = self.clean_company_name(original_code)
            if cleaned_original != original_code:
                result = try_lookup(cleaned_original, "cleaned")
                if result:
                    return result
            
        
        # If no lookup found, return original code as-is (preserve whatever value we have)
        return original_code

    def standardize_extracted_data(self, extracted_data: List[Dict]) -> List[Dict]:
        """Standardize NSE codes in extracted data using CSV lookup"""
        if not extracted_data:
            return extracted_data
        
        print(f"\n🔍 Standardizing NSE codes for {len(extracted_data)} records...")
        
        standardized_data = []
        lookup_count = 0
        
        for item in extracted_data:
            original_nse_code = item.get('nse_code', '')
            
            # Standardize the NSE code
            standardized_nse_code = self.standardize_nse_code(original_nse_code)
            
            # Track if lookup was used
            if standardized_nse_code != original_nse_code:
                lookup_count += 1
            
            # Create standardized item
            standardized_item = item.copy()
            standardized_item['nse_code'] = standardized_nse_code
            standardized_data.append(standardized_item)
        
        print(f"✅ Standardization complete: {lookup_count} codes updated via CSV lookup")
        return standardized_data

    def load_smallcase_data_from_sheets(self) -> tuple:
        """Load both smallcase and advisory data from Google Sheets"""
        try:
            if not self.gc:
                print("Google Sheets client not initialized")
                return [], []
            
            print(f"Attempting to open input spreadsheet from URL: {self.sub_smallcase_list}")
            
            # Try to open the sheet by URL
            spreadsheet = self.get_input_spreadsheet()
            if not spreadsheet:
                return [], []
            
            print(f"Successfully opened spreadsheet: {spreadsheet.title}")
            try:
                sheet = spreadsheet.worksheet("Sheet1")
                print(f"Accessing worksheet: {sheet.title}")
            except Exception as e:
                print(f"Error accessing Sheet1: {e}")
                return [], []
            
            # Get all records (skipping header row)
            print("Fetching all records from the sheet...")
            records = sheet.get_all_records()
            print(f"Found {len(records)} records in the sheet")
            
            # Debug: print first record structure
            if records:
                print(f"First record keys: {list(records[0].keys())}")
                print(f"First record: {records[0]}")
            
            active_smallcases = []
            active_advisories = []
            
            for i, record in enumerate(records):
                status = record.get('Status', '').strip().lower()
                entry_type = record.get('Type', '').strip().lower()
                print(f"Record {i+1}: Type = '{entry_type}', Status = '{status}'")
                
                if status == 'active':
                    name = record.get('Name', '').strip()
                    sheet_name = record.get('Google Sheets File Name', '').strip()
                    sheet_link = record.get('Google Sheets File Link', '').strip()
                    skip_rebalance = record.get('Skip Rebalance', '').strip()
                    
                    if entry_type == 'smallcase':
                        print(f"  Active smallcase found: {name}")
                        active_smallcases.append({
                            'name': name,
                            'sheet_name': sheet_name,
                            'sheet_link': sheet_link,
                            'type': 'smallcase',
                            'skip_rebalance': skip_rebalance
                        })
                    elif entry_type == 'advisory':
                        print(f"  Active advisory found: {name}")
                        active_advisories.append({
                            'name': name,
                            'sheet_name': sheet_name,
                            'sheet_link': sheet_link,
                            'type': 'advisory',
                            'sheet_last_updated': record.get('Sheet Last Updated', '').strip()
                        })
            
            print(f"Loaded {len(active_smallcases)} active smallcases and {len(active_advisories)} active advisories from Google Sheets")
            return active_smallcases, active_advisories
            
        except Exception as e:
            print(f"Error loading data from Google Sheets: {e}")
            print(f"Error type: {type(e)}")
            import traceback
            traceback.print_exc()
            return [], []

    def _load_content_hash_cache(self) -> dict:
        """Load persisted per-sheet content hashes used for change detection"""
        if os.path.exists(self.content_hash_cache_file):
            try:
                with open(self.content_hash_cache_file, 'r') as f:
                    return json.load(f)
            except (json.JSONDecodeError, IOError):
                return {}
        return {}

    def _save_content_hash_cache(self) -> None:
        """Persist per-sheet content hashes to disk"""
        try:
            with open(self.content_hash_cache_file, 'w') as f:
                json.dump(self.content_hash_cache, f, indent=2)
        except IOError as e:
            print(f"Error saving content hash cache: {e}")

    def get_sheet_last_modified_date(self, sheet_link: str, all_values: Optional[List[List[str]]] = None, smallcase_name: Optional[str] = None) -> Optional[datetime]:
        """Get an effective 'last modified' date for a sheet via content-hash change detection.

        Drive API's modifiedTime is blocked by VPC-SC in this environment, and the Sheets API
        doesn't expose a modification timestamp at all. Instead, we hash the sheet's content and
        compare it to the hash recorded on the previous run: if it changed (or this is the first
        time we've seen this sheet), 'now' becomes the effective last-modified time; otherwise we
        return the timestamp from the last run in which the content actually changed.
        """
        try:
            if not self.gc or not sheet_link:
                return None

            if sheet_link in self.no_access_links:
                return None

            # Check in-memory cache first (avoids duplicate work within a single run)
            if sheet_link in self.sheet_metadata_cache:
                return self.sheet_metadata_cache[sheet_link]

            # Extract sheet ID from the link
            if '/spreadsheets/d/' in sheet_link:
                sheet_id = sheet_link.split('/spreadsheets/d/')[1].split('/')[0]
            else:
                return None

            if all_values is None:
                def get_sheet_data():
                    sheet = self.gc.open_by_key(sheet_id).sheet1
                    return sheet.get_all_values()

                all_values = self.execute_with_retry(get_sheet_data)

            if not all_values:
                return None

            content_hash = hashlib.sha256(json.dumps(all_values).encode('utf-8')).hexdigest()
            cached_entry = self.content_hash_cache.get(sheet_link)

            if cached_entry and cached_entry.get('hash') == content_hash:
                last_changed = datetime.fromisoformat(cached_entry['last_changed'])
                if smallcase_name and cached_entry.get('name') != smallcase_name:
                    cached_entry['name'] = smallcase_name
                    self._save_content_hash_cache()
            else:
                last_changed = datetime.now()
                self.content_hash_cache[sheet_link] = {
                    'name': smallcase_name,
                    'hash': content_hash,
                    'last_changed': last_changed.isoformat()
                }
                self._save_content_hash_cache()

            self.sheet_metadata_cache[sheet_link] = last_changed
            return last_changed

        except Exception as e:
            self._mark_no_access(sheet_link, e)
            print(f"Error in get_sheet_last_modified_date for {sheet_link}: {e}")
            return None

    NO_ACCESS = "No Access"

    @staticmethod
    def _is_access_error(e: Exception) -> bool:
        """True if the error means the service account lacks access to the file (not quota/policy errors)"""
        msg = str(e).lower()
        if any(k in msg for k in ('quota', 'rate limit', 'ratelimit', 'vpc', "organization's policy")):
            return False
        if isinstance(e, (PermissionError, gspread.exceptions.SpreadsheetNotFound)):
            return True
        if isinstance(e, gspread.exceptions.APIError):
            return getattr(e.response, 'status_code', None) in (401, 403, 404)
        if isinstance(e, HttpError):
            return getattr(e.resp, 'status', None) in (401, 403, 404)
        return False

    def _mark_no_access(self, sheet_link: str, e: Exception) -> bool:
        """Record the sheet as inaccessible if the error is an access error"""
        if sheet_link and self._is_access_error(e):
            if sheet_link not in self.no_access_links:
                print(f"NO ACCESS to sheet: {sheet_link} ({type(e).__name__})")
            self.no_access_links.add(sheet_link)
            return True
        return False

    def execute_with_retry(self, func, *args, **kwargs):
        """Execute a function with retry logic for API rate limits"""
        for attempt in range(self.max_retries):
            try:
                result = func(*args, **kwargs)
                time.sleep(self.api_call_delay)  # Rate limiting delay
                return result
            except (HttpError, Exception) as e:
                if hasattr(e, 'resp') and e.resp.status == 429:  # Rate limit error
                    wait_time = (2 ** attempt) * 10  # Exponential backoff: 10, 20, 40 seconds
                    print(f"Rate limit exceeded. Waiting {wait_time} seconds before retry {attempt + 1}/{self.max_retries}")
                    time.sleep(wait_time)
                elif "429" in str(e) or "Quota exceeded" in str(e):
                    wait_time = (2 ** attempt) * 10
                    print(f"Rate limit exceeded. Waiting {wait_time} seconds before retry {attempt + 1}/{self.max_retries}")
                    time.sleep(wait_time)
                else:
                    print(f"Non-rate-limit error on attempt {attempt + 1}: {e}")
                    if self._is_access_error(e):
                        raise e  # Retrying will not grant access
                    if attempt == self.max_retries - 1:
                        raise e
                    time.sleep(5)  # Short delay for other errors
        
        print(f"Failed after {self.max_retries} attempts")
        return None

    def update_sheet1_columns(self, smallcases: List[Dict]) -> None:
        """Update Last Rebalanced and Sheet Last Updated columns in Sheet1"""
        try:
            if not self.gc:
                print("Google Sheets client not initialized")
                return
            
            spreadsheet = self.get_input_spreadsheet()
            if not spreadsheet:
                return
            sheet1 = spreadsheet.worksheet("Sheet1")
            
            # Get all records and headers
            records = sheet1.get_all_records()
            headers = sheet1.row_values(1)
            
            # Find column indices
            last_rebalanced_col = None
            sheet_updated_col = None
            
            for i, header in enumerate(headers):
                if header.strip() == 'Last Rebalanced':
                    last_rebalanced_col = i + 1  # +1 for 1-based indexing
                elif header.strip() == 'Sheet Last Updated':
                    sheet_updated_col = i + 1
            
            # Prepare batch updates
            updates = []
            update_count = 0
            
            # Process each record
            for i, record in enumerate(records):
                status = record.get('Status', '').strip().lower()
                entry_type = record.get('Type', '').strip().lower()
                
                if status == 'active':
                    name = record.get('Name', '').strip()
                    sheet_link = record.get('Google Sheets File Link', '').strip()
                    row_num = i + 2  # +2 because records starts from row 2
                    
                    # Only process Last Rebalanced for Smallcase type (not Advisory)
                    if entry_type == 'smallcase':
                        # Find matching smallcase in fetched data
                        matching_sc = None
                        for sc in smallcases:
                            if name.lower() == sc['name'].lower():  # Exact match
                                matching_sc = sc
                                break
                        
                        # Prepare Last Rebalanced update
                        if matching_sc and matching_sc['lastRebalanced'] and last_rebalanced_col:
                            try:
                                rebalanced_date = matching_sc['lastRebalanced'].split('T')[0]
                                col_letter = chr(ord('A') + last_rebalanced_col - 1)
                                updates.append({
                                    'range': f'{col_letter}{row_num}',
                                    'values': [[rebalanced_date]]
                                })
                                print(f"Prepared Last Rebalanced update for {name}: {rebalanced_date}")
                                update_count += 1
                            except Exception as e:
                                print(f"Error preparing Last Rebalanced for {name}: {e}")
                    elif entry_type == 'advisory':
                        print(f"Skipping Last Rebalanced update for Advisory: {name}")
                    
                    # Store for later batch processing of sheet metadata
                    # We'll get this data when processing individual sheets
            
            # Execute all updates in a single batch
            if updates:
                try:
                    sheet1.batch_update(updates)
                    print(f"Successfully executed {update_count} updates in batch for Sheet1")
                except Exception as e:
                    print(f"Error executing batch updates: {e}")
            else:
                print("No updates to perform for Sheet1")
        
        except Exception as e:
            print(f"Error updating Sheet1 columns: {e}")

    def is_valid_weightage(self, weightage_str: str) -> bool:
        """Check if weightage value is valid (not empty or zero)"""
        if not weightage_str or str(weightage_str).strip() == '':
            return False
        
        # Convert to string and handle pandas/Excel NaN values
        weightage_str = str(weightage_str).strip()
        
        # Check for common empty/invalid values
        if weightage_str.lower() in ['nan', 'none', 'null', '']:
            return False
        
        # Clean the string
        cleaned = weightage_str.replace('%', '').replace(' ', '')
        
        try:
            value = float(cleaned)
            return value != 0.0
        except ValueError:
            return False

    def parse_weightage_value(self, weightage_str: str) -> Optional[float]:
        """Normalize a raw weightage cell to a percentage-scale number.

        Different sheets express the same weight differently - 4.6, 4.6%, 0.046, and 0.046%
        are all meant to be 4.6. A '%' sign carries no scale information by itself (people use
        it inconsistently with both fraction and percent-style numbers), so the scale is
        inferred from magnitude: anything smaller than 1 is treated as a fraction and scaled
        up by 100.
        """
        if not weightage_str or not str(weightage_str).strip():
            return None

        cleaned = str(weightage_str).strip().replace('%', '').replace(' ', '')
        if not cleaned or cleaned.lower() in ['nan', 'none', 'null']:
            return None

        try:
            value = float(cleaned)
        except ValueError:
            return None

        if value != 0.0 and abs(value) < 1:
            value *= 100

        return value

    def get_special_row_range(self, smallcase_name: str) -> tuple:
        """Get special row range for specific smallcases"""
        special_ranges = {
            "Nanocap Champs Theme": (2, 21),
            "ETF Tactical Asset Allocation": (22, 41),
            "Lotusdew Super Concentrated Fundamental": (42, 61)
        }
        return special_ranges.get(smallcase_name, None)

    def read_individual_sheet_data_and_metadata(self, sheet_link: str, smallcase_name: str) -> tuple:
        """Read NSE Code/Weightage data and last modified date from individual Google Sheets in one operation"""
        try:
            if not self.gc or not sheet_link:
                return [], None

            print(f"Processing sheet for: {smallcase_name}")
            print(f"Sheet URL: {sheet_link}")

            # Try to open as Google Sheets first (most common case)
            try:
                return self.read_google_sheets_data(sheet_link, smallcase_name, {})
            except Exception as e:
                print(f"Not a Google Sheets file or error opening: {e}")
                # Try as Excel file
                try:
                    # Extract sheet ID for Excel download
                    sheet_id = None
                    if '/spreadsheets/d/' in sheet_link:
                        sheet_id = sheet_link.split('/spreadsheets/d/')[1].split('/')[0]
                    elif 'id=' in sheet_link:
                        match = re.search(r'id=([a-zA-Z0-9-_]+)', sheet_link)
                        if match:
                            sheet_id = match.group(1)

                    if sheet_id:
                        return self.read_excel_data(sheet_id, smallcase_name, {})
                    else:
                        print(f"Could not extract sheet ID from URL: {sheet_link}")
                        return [], None
                except Exception as e2:
                    print(f"Also not an Excel file or error: {e2}")
                    return [], None

        except Exception as e:
            print(f"Error reading sheet data for {smallcase_name}: {e}")
            import traceback
            traceback.print_exc()
            return [], None

    def read_google_sheets_data(self, sheet_link: str, smallcase_name: str, file_info: dict) -> tuple:
        """Read data from Google Sheets file"""
        try:
            # Get sheet data using gspread (same way as main sheet)
            def get_sheet_data():
                # Open sheet by URL (same method that works for main sheet)
                sheet = self.gc.open_by_url(sheet_link).sheet1
                all_values = sheet.get_all_values()
                return all_values

            all_values = self.execute_with_retry(get_sheet_data)
            if not all_values:
                print(f"Failed to get data for {smallcase_name}")
                return [], None

            # Try to get last modified date using get_sheet_last_modified_date, but don't fail if it doesn't work
            last_modified_date = None
            try:
                last_modified_date = self.get_sheet_last_modified_date(sheet_link, all_values=all_values, smallcase_name=smallcase_name)
                if last_modified_date:
                    print(f"Got metadata for {smallcase_name}: last modified {last_modified_date}")
            except Exception as e:
                print(f"Could not get metadata for {smallcase_name}, continuing without it: {e}")
                # Continue without metadata - not critical
                pass

            if not all_values:
                return [], last_modified_date

            return self.process_sheet_data(all_values, smallcase_name, last_modified_date)

        except Exception as e:
            self._mark_no_access(sheet_link, e)
            print(f"Error reading Google Sheets data for {smallcase_name}: {e}")
            return [], None

    def read_excel_data(self, sheet_id: str, smallcase_name: str, file_info: dict) -> tuple:
        """Read data from Excel (.xlsx/.xls) file"""
        try:
            # Get metadata and download file content
            def get_excel_data_and_metadata():
                scope = ['https://www.googleapis.com/auth/drive']
                creds = Credentials.from_service_account_info(self.config['google_service_account'], scopes=scope)
                drive_service = build('drive', 'v3', credentials=creds)
                
                # Get file metadata
                file_metadata = drive_service.files().get(fileId=sheet_id, fields='modifiedTime').execute()
                
                # Download file content
                file_content = drive_service.files().get_media(fileId=sheet_id).execute()
                
                return file_content, file_metadata
            
            result = self.execute_with_retry(get_excel_data_and_metadata)
            if not result:
                print(f"Failed to download Excel file for {smallcase_name}")
                return [], None
            
            file_content, file_metadata = result
            
            # Parse last modified date
            last_modified_date = None
            if file_metadata and file_metadata.get('modifiedTime'):
                try:
                    modified_time_str = file_metadata.get('modifiedTime')
                    modified_time = datetime.fromisoformat(modified_time_str.replace('Z', '+00:00'))
                    last_modified_date = modified_time.replace(tzinfo=None)
                except Exception as e:
                    print(f"Error parsing modified time for {smallcase_name}: {e}")
            
            # Read Excel file using pandas
            try:
                # Create BytesIO object from file content
                excel_file = io.BytesIO(file_content)
                
                # Read the first sheet (assuming it's the main data sheet)
                df = pd.read_excel(excel_file, sheet_name=0)
                
                # Convert DataFrame to list of lists (similar to Google Sheets format)
                all_values = []
                
                # Add headers
                all_values.append(df.columns.tolist())
                
                # Add data rows
                for _, row in df.iterrows():
                    # Convert all values to strings (to match Google Sheets behavior)
                    row_values = [str(val) if pd.notna(val) else '' for val in row.values]
                    all_values.append(row_values)
                
                print(f"Successfully read Excel file: {len(all_values)} total rows (including header)")
                
                return self.process_sheet_data(all_values, smallcase_name, last_modified_date)
                
            except Exception as e:
                print(f"Error parsing Excel file for {smallcase_name}: {e}")
                return [], last_modified_date
            
        except Exception as e:
            if self._is_access_error(e):
                for sd in list(self.smallcase_data) + list(self.advisory_data):
                    if sd['sheet_link'] and sheet_id in sd['sheet_link']:
                        self._mark_no_access(sd['sheet_link'], e)
            print(f"Error reading Excel data for {smallcase_name}: {e}")
            return [], None

    def process_sheet_data(self, all_values: List[List[str]], smallcase_name: str, last_modified_date) -> tuple:
        """Process sheet data (common logic for both Google Sheets and Excel)"""
        try:
            # Get headers (first row)
            headers = all_values[0]
            
            # Find column indices
            nse_code_col = None
            weightage_col = None
            name_of_stock_col = None
            name_of_stock_titlecase_col = None
            
            for i, header in enumerate(headers):
                header_stripped = str(header).strip()
                header_lower = header_stripped.lower()
                if header_lower == 'nse code':
                    nse_code_col = i
                elif header_lower == 'weightage':
                    weightage_col = i
                elif header_stripped == 'Name of stock':  # Exact match for "Name of stock"
                    name_of_stock_col = i
                elif header_stripped == 'Name of Stock':  # Exact match for "Name of Stock"
                    name_of_stock_titlecase_col = i
            
            if weightage_col is None:
                print(f"Weightage column not found in {smallcase_name}")
                print(f"Available columns: {headers}")
                return [], last_modified_date
            
            # Determine row range to process
            special_range = self.get_special_row_range(smallcase_name)
            if special_range:
                start_row, end_row = special_range
                data_rows = all_values[start_row-1:end_row]  # -1 because list is 0-indexed
                print(f"Using special range for {smallcase_name}: rows {start_row}-{end_row} (total: {len(data_rows)} rows)")
            else:
                data_rows = all_values[1:]  # Skip header row
                print(f"Using all data rows for {smallcase_name}: {len(data_rows)} rows (excluding header)")
            
            extracted_data = []
            valid_rows = 0
            empty_weightage = 0
            zero_weightage = 0
            missing_nse_code = 0
            insufficient_columns = 0
            rows_with_weightage = 0
            
            # First pass: count rows with non-empty weightage
            for row in data_rows:
                if len(row) > weightage_col:
                    weightage = str(row[weightage_col]).strip() if weightage_col < len(row) else ''
                    if weightage and weightage != '0' and weightage != '0.0' and weightage != '0%' and weightage.lower() != 'nan':
                        rows_with_weightage += 1
            
            print(f"Weightage analysis for {smallcase_name}:")
            print(f"  - Total rows to check: {len(data_rows)}")
            print(f"  - Rows with non-empty/non-zero weightage: {rows_with_weightage}")
            
            # Second pass: process rows
            for row in data_rows:
                if len(row) <= max(nse_code_col or 0, weightage_col, name_of_stock_col or 0, name_of_stock_titlecase_col or 0):
                    insufficient_columns += 1
                    continue
                
                # Special case: Stop processing for "Omni SmallCap Supertrons Fundamental" if "OLD COMPOSITION" found
                if smallcase_name == "Omni SmallCap Supertrons Fundamental":
                    # Check if any cell in this row contains "OLD COMPOSITION" (case insensitive)
                    row_contains_old_composition = any(
                        "old composition" in str(cell).lower().strip() 
                        for cell in row if cell
                    )
                    if row_contains_old_composition:
                        print(f"Found 'OLD COMPOSITION' in {smallcase_name} - stopping processing here")
                        break
                
                # Check for "total" in key columns (case insensitive) - skip these rows
                skip_row = False
                
                # Check NSE Code column
                if nse_code_col is not None and nse_code_col < len(row):
                    nse_value = str(row[nse_code_col]).strip().lower()
                    if nse_value in ['total', 'total %', 'total weightage', 'total weigtage']:
                        skip_row = True
                        print(f"Skipping row with '{nse_value}' in NSE Code column for {smallcase_name}")
                
                # Check Name of Stock columns
                if not skip_row and name_of_stock_col is not None and name_of_stock_col < len(row):
                    stock_name_value = str(row[name_of_stock_col]).strip().lower()
                    if stock_name_value in ['total', 'total %', 'total weightage', 'total weigtage']:
                        skip_row = True
                        print(f"Skipping row with '{stock_name_value}' in 'Name of stock' column for {smallcase_name}")
                
                if not skip_row and name_of_stock_titlecase_col is not None and name_of_stock_titlecase_col < len(row):
                    stock_name_value = str(row[name_of_stock_titlecase_col]).strip().lower()
                    if stock_name_value in ['total', 'total %', 'total weightage', 'total weigtage']:
                        skip_row = True
                        print(f"Skipping row with '{stock_name_value}' in 'Name of Stock' column for {smallcase_name}")
                
                # Check Weightage column
                if not skip_row and weightage_col < len(row):
                    weightage_value = str(row[weightage_col]).strip().lower()
                    if weightage_value in ['total', 'total %', 'total weightage', 'total weigtage']:
                        skip_row = True
                        print(f"Skipping row with '{weightage_value}' in Weightage column for {smallcase_name}")
                
                if skip_row:
                    continue
                
                # Get weightage value
                weightage = str(row[weightage_col]).strip() if weightage_col < len(row) else ''
                
                # Check if weightage is valid
                if not self.is_valid_weightage(weightage):
                    if not weightage or weightage.strip() == '' or weightage.lower() == 'nan':
                        empty_weightage += 1
                    else:
                        # Check if it's zero
                        cleaned = weightage.strip().replace('%', '').replace(' ', '')
                        try:
                            if float(cleaned) == 0.0:
                                zero_weightage += 1
                            else:
                                empty_weightage += 1  # Other invalid formats
                        except ValueError:
                            empty_weightage += 1
                    continue
                
                # Get final NSE code value (priority: NSE Code -> Name of stock -> Name of Stock)
                final_nse_code = ''
                
                # Priority 1: Try NSE Code column first
                if nse_code_col is not None and nse_code_col < len(row):
                    final_nse_code = str(row[nse_code_col]).strip()
                
                # Priority 2: If NSE Code is empty, try 'Name of stock' column
                if not final_nse_code and name_of_stock_col is not None and name_of_stock_col < len(row):
                    final_nse_code = str(row[name_of_stock_col]).strip()
                
                # Priority 3: If still empty, try 'Name of Stock' column
                if not final_nse_code and name_of_stock_titlecase_col is not None and name_of_stock_titlecase_col < len(row):
                    final_nse_code = str(row[name_of_stock_titlecase_col]).strip()
                
                if final_nse_code and final_nse_code.lower() != 'nan':
                    extracted_data.append({
                        'nse_code': final_nse_code,
                        'weightage': weightage,
                        'weightage_value': self.parse_weightage_value(weightage),
                        'smallcase_name': smallcase_name
                    })
                    valid_rows += 1
                else:
                    missing_nse_code += 1
            
            print(f"Processing breakdown for {smallcase_name}:")
            print(f"  - Rows with valid weightage & NSE code: {valid_rows}")
            print(f"  - Rows with valid weightage but missing NSE code: {missing_nse_code}")
            print(f"  - Rows with empty weightage: {empty_weightage}")
            print(f"  - Rows with zero weightage: {zero_weightage}")
            print(f"  - Rows with insufficient columns: {insufficient_columns}")
            print(f"  - Final records for aggregation: {len(extracted_data)}")
            
            return extracted_data, last_modified_date
            
        except Exception as e:
            print(f"Error processing sheet data for {smallcase_name}: {e}")
            return [], last_modified_date

    def aggregate_nse_data(self, all_data: List[Dict]) -> List[Dict]:
        """Group by NSE Code and aggregate smallcase names, counts, and total weightage"""
        nse_groups = {}

        for item in all_data:
            # Normalize to uppercase so the same NSE code isn't split across
            # groups due to inconsistent casing between source sheets
            nse_code = item['nse_code'].strip().upper()
            smallcase_name = item['smallcase_name']
            weightage_value = item.get('weightage_value') or 0.0

            if nse_code not in nse_groups:
                nse_groups[nse_code] = {
                    'smallcase_names': set(),
                    'total_weightage': 0.0
                }

            nse_groups[nse_code]['smallcase_names'].add(smallcase_name)
            nse_groups[nse_code]['total_weightage'] += weightage_value

        # Convert to final format
        aggregated = []
        for nse_code, data in nse_groups.items():
            smallcase_names_str = ', '.join(sorted(data['smallcase_names']))
            count = len(data['smallcase_names'])

            aggregated.append({
                'nse_code': nse_code,
                'smallcase_count': count,
                'smallcase_names': smallcase_names_str,
                'total_weightage': round(data['total_weightage'], 2)
            })

        # Sort by NSE Code
        aggregated.sort(key=lambda x: x['nse_code'])
        return aggregated

    def update_additional_output_sheet(self, aggregated_data: List[Dict]) -> None:
        """Update Sheet1 with aggregated data (columns A, B, C, D) in stocks_list - HEADERS PRESERVED

        Columns: A=NSE Code, B=Smallcase Count, C=Total Weightage, D=Smallcase Name.
        Columns after D are untouched - they carry the user's own conditional formatting/formulas.
        """
        try:
            if not self.gc:
                print("Google Sheets client not initialized")
                return

            print(f"Updating output2 (stocks_list): {self.sub_smallcase_stocks}")
            try:
                spreadsheet = self.gc.open_by_url(self.sub_smallcase_stocks)
                print(f"Successfully opened output2 spreadsheet: {spreadsheet.title}")
            except Exception as e:
                print(f"Error opening output2 spreadsheet: {e}")
                return

            # Try to get Sheet1, create if it doesn't exist
            try:
                sheet1 = spreadsheet.worksheet("Sheet1")
                print("Found existing Sheet1 in output2 spreadsheet")
            except:
                sheet1 = spreadsheet.add_worksheet(title="Sheet1", rows=1000, cols=10)
                print("Created new Sheet1 in output2 spreadsheet")

            # One-time layout migration: if column C isn't already "Total Weightage", it holds
            # the old "Smallcase Name" layout. Insert a new blank column at C so the existing
            # C, D, E, ... (including the user's formulas/conditional formatting) shift right to
            # D, E, F, ... untouched, then claim the freed-up C for Total Weightage.
            headers_row = sheet1.row_values(1)
            if headers_row and len(headers_row) >= 3 and headers_row[2].strip() and headers_row[2].strip() != 'Total Weightage':
                print(f"Migrating output2 layout: inserting new column C (old C header was '{headers_row[2]}')")
                spreadsheet.batch_update({
                    "requests": [{
                        "insertDimension": {
                            "range": {"sheetId": sheet1.id, "dimension": "COLUMNS", "startIndex": 2, "endIndex": 3},
                            "inheritFromBefore": False
                        }
                    }]
                })
                print("Inserted new column C - old C, D, E, ... shifted to D, E, F, ...")
                headers_row = sheet1.row_values(1)

            # Check if headers exist, if not add them
            try:
                if not headers_row or len(headers_row) < 4 or headers_row[2].strip() != 'Total Weightage':
                    headers = ['NSE Code', 'Smallcase Count', 'Total Weightage', 'Smallcase Name']
                    sheet1.update(values=[headers], range_name='A1:D1')
                    print("Set headers for columns A, B, C, D in output2 sheet")
                else:
                    print(f"Headers already exist in output2 sheet: {headers_row[:4]}")
            except:
                headers = ['NSE Code', 'Smallcase Count', 'Total Weightage', 'Smallcase Name']
                sheet1.update(values=[headers], range_name='A1:D1')
                print("Set headers for columns A, B, C, D in output2 sheet")

            # Clear only the data in columns A, B, C, D (preserve other columns and KEEP HEADERS IN ROW 1)
            if aggregated_data:
                # First, clear existing data in columns A-D (but PRESERVE the header row)
                existing_data = sheet1.get_all_values()
                if len(existing_data) > 1:  # If there are data rows beyond header
                    # Clear only columns A-D from row 2 onwards (PRESERVE ROW 1 HEADERS)
                    last_row = len(existing_data)
                    clear_range = f'A2:D{last_row}'
                    sheet1.batch_clear([clear_range])
                    print(f"Cleared existing data in range {clear_range} in output2 sheet (HEADERS PRESERVED)")

                # Add new data to columns A-D only, pre-sorted by Smallcase Count descending
                sorted_data = sorted(aggregated_data, key=lambda x: x['smallcase_count'], reverse=True)
                data_rows = []
                for item in sorted_data:
                    data_rows.append([
                        item['nse_code'],
                        item['smallcase_count'],
                        item.get('total_weightage', 0),
                        item['smallcase_names']
                    ])

                # Update only columns A-D with new data (starting from row 2, HEADERS IN ROW 1 UNTOUCHED)
                end_row = len(data_rows) + 1
                sheet1.update(values=data_rows, range_name=f'A2:D{end_row}')
                print(f"Updated columns A-D in output2 sheet with {len(data_rows)} records")
                print("Row 1 headers and other columns (E, F, etc.) preserved with formulas and formatting")

                # Google Sheets doesn't keep a sort "live" across API writes - a sort applied
                # in the sheet UI stays pinned to the old row order once we overwrite the cells.
                # Remove and reapply a fresh descending sort on Smallcase Count (column B) so the
                # sheet always reflects the latest order after every update.
                self.sort_output_sheet_by_smallcase_count(sheet1)
            else:
                # If no data, clear only columns A-D (KEEP HEADERS IN ROW 1)
                existing_data = sheet1.get_all_values()
                if len(existing_data) > 1:
                    last_row = len(existing_data)
                    clear_range = f'A2:D{last_row}'
                    sheet1.batch_clear([clear_range])
                    print(f"Cleared data in columns A-D in output2 sheet (HEADERS PRESERVED, no new data to add)")

            # Apply filters to the output sheet
            self.apply_filters_to_output_sheet(sheet1)

        except Exception as e:
            print(f"Error updating additional output sheet: {e}")

    def sort_output_sheet_by_smallcase_count(self, sheet) -> None:
        """Sort the output sheet by Smallcase Count (column B) descending, columns A-D only.

        A sort applied through the Sheets UI or a prior API call doesn't stay "attached" to the
        data - once we overwrite columns A-D with fresh values, the sheet keeps whatever order we
        wrote them in. So on every update we remove the existing sort state and reapply a fresh
        descending sort here. The sort range is limited to A:D - columns after D carry conditional
        formatting and formulas the user added manually, and must never be touched, cleared, or
        reordered by this script.
        """
        try:
            all_values = sheet.get_all_values()
            if not all_values or len(all_values) <= 1:
                print("No data to sort in output sheet")
                return

            last_row = len(all_values)
            sort_range = f'A2:D{last_row}'
            sheet.sort((2, 'des'), range=sort_range)
            print(f"Sorted {sort_range} by Smallcase Count (column B) descending (columns after D untouched)")
        except Exception as e:
            print(f"Error sorting output sheet by Smallcase Count: {e}")

    def apply_filters_to_output_sheet(self, sheet) -> None:
        """Apply filters to the additional output sheet (carefully to preserve other columns)"""
        try:
            # Get the actual range of data to determine filter scope
            all_values = sheet.get_all_values()
            if not all_values or len(all_values) <= 1:
                print("No data to filter in output sheet")
                return
            
            # Find the last row with data in any column
            last_row = len(all_values)
            
            # Find the last column with data
            max_cols = 0
            for row in all_values:
                if len(row) > max_cols:
                    max_cols = len(row)
            
            # Ensure we include at least columns A, B, C, D and any additional columns with data
            last_col = max(4, max_cols)  # At least D column, or the last column with data
            last_col_letter = chr(ord('A') + last_col - 1)
            
            # First remove any existing filters (carefully)
            try:
                sheet.clear_basic_filter()
                print("Cleared existing filters in output sheet")
            except:
                pass  # No filters to remove
            
            # Apply new filters to the full data range (includes user's additional columns)
            filter_range = f'A1:{last_col_letter}{last_row}'
            sheet.set_basic_filter(filter_range)
            print(f"Applied filters to range {filter_range} in output sheet (preserves all columns)")
            
        except Exception as e:
            print(f"Error applying filters to output sheet: {e}")

    def process_all_sheets_data(self) -> None:
        """Process all individual smallcase and advisory sheets and aggregate the data, also update Sheet1 last modified dates"""
        try:
            all_extracted_data = []
            sheet_metadata = {}  # Store last modified dates for Sheet1 updates
            sheets_to_process = (
                [sc for sc in self.smallcase_data if sc['sheet_link']]
                + [adv for adv in self.advisory_data if adv['sheet_link']]
            )
            total_sheets = len(sheets_to_process)
            processed_count = 0

            print(f"Starting to process {total_sheets} individual sheets (smallcase + advisory)...")

            # Process each active smallcase and advisory sheet
            for sc_data in sheets_to_process:
                if sc_data['sheet_link']:
                    processed_count += 1
                    print(f"[{processed_count}/{total_sheets}] Processing: {sc_data['name']} ({sc_data['type']})")

                    try:
                        # Extract data and metadata from the individual sheet in one operation
                        sheet_data, last_modified = self.read_individual_sheet_data_and_metadata(
                            sc_data['sheet_link'], sc_data['name']
                        )
                        all_extracted_data.extend(sheet_data)

                        # Store metadata for Sheet1 updates and cache (only smallcase entries use
                        # this for the "Sheet Last Updated" column - advisory dates are handled
                        # separately by process_advisory_sheets/update_sheet1_advisory_dates)
                        if last_modified and sc_data['type'] == 'smallcase':
                            sheet_metadata[sc_data['name']] = last_modified
                        if last_modified:
                            self.sheet_metadata_cache[sc_data['sheet_link']] = last_modified

                        print(f"Successfully processed {sc_data['name']}: {len(sheet_data)} records")
                    except Exception as e:
                        print(f"Failed to process {sc_data['name']}: {e}")
                        # Continue with next sheet even if one fails
                        continue

                    # Add a small delay between sheets to avoid rate limits
                    if processed_count < total_sheets:
                        print(f"Waiting {self.api_call_delay} seconds before next sheet...")
                        time.sleep(self.api_call_delay)

            print(f"Completed processing all sheets. Total records extracted: {len(all_extracted_data)}")

            # Update Sheet1 with last modified dates
            if sheet_metadata:
                print("Updating Sheet1 with last modified dates...")
                self.update_sheet1_last_modified_dates(sheet_metadata)
            
            # Standardize NSE codes using CSV lookup before aggregation
            standardized_data = self.standardize_extracted_data(all_extracted_data)
            
            # Aggregate the standardized data
            aggregated = self.aggregate_nse_data(standardized_data)

            # Update sub_smallcase_stocks with aggregated data
            print("Updating sub_smallcase_stocks with aggregated data...")
            self.update_additional_output_sheet(aggregated)

            # Store for potential future use
            self.aggregated_data = aggregated

            print(f"Successfully processed all sheets. Total unique NSE codes: {len(aggregated)}")
            
        except Exception as e:
            print(f"Error processing all sheets data: {e}")

    def update_sheet1_last_modified_dates(self, sheet_metadata: Dict[str, datetime]) -> None:
        """Update Sheet1 with last modified dates collected during sheet processing"""
        try:
            if not self.gc or not sheet_metadata:
                return
            
            spreadsheet = self.get_input_spreadsheet()
            if not spreadsheet:
                return
            sheet1 = spreadsheet.worksheet("Sheet1")
            
            # Get all records and headers
            records = sheet1.get_all_records()
            headers = sheet1.row_values(1)
            
            # Find Sheet Last Updated column
            sheet_updated_col = None
            for i, header in enumerate(headers):
                if header.strip() == 'Sheet Last Updated':
                    sheet_updated_col = i + 1
                    break
            
            if not sheet_updated_col:
                print("Sheet Last Updated column not found")
                return
            
            # Prepare batch updates for last modified dates
            updates = []
            update_count = 0
            
            for i, record in enumerate(records):
                name = record.get('Name', '').strip()
                entry_type = record.get('Type', '').strip().lower()
                
                # Only update sheet dates for smallcase entries (not advisory)
                if entry_type == 'smallcase' and name in sheet_metadata:
                    last_modified = sheet_metadata[name]
                    modified_date = last_modified.strftime('%Y-%m-%d')
                    row_num = i + 2  # +2 because records starts from row 2
                    col_letter = chr(ord('A') + sheet_updated_col - 1)
                    
                    updates.append({
                        'range': f'{col_letter}{row_num}',
                        'values': [[modified_date]]
                    })
                    print(f"Prepared Sheet Last Updated for {name}: {modified_date}")
                    update_count += 1
            
            # Execute batch update
            if updates:
                sheet1.batch_update(updates)
                print(f"Successfully updated {update_count} Sheet Last Updated dates")
            
        except Exception as e:
            print(f"Error updating Sheet1 last modified dates: {e}")

    def process_advisory_sheets(self) -> tuple:
        """Process advisory sheets and return recently updated and overdue advisories"""
        try:
            if not self.advisory_data:
                print("No advisory data loaded from Google Sheets")
                return [], []
            
            print(f"Processing {len(self.advisory_data)} advisory sheets...")
            
            recently_updated = []  # Updated in last 2 days
            long_overdue = []      # Not updated in last 4 weeks
            
            current_time = datetime.now()
            two_days_ago = current_time - timedelta(days=2)
            four_weeks_ago = current_time - timedelta(weeks=4)
            
            for advisory in self.advisory_data:
                if advisory['sheet_link']:
                    print(f"Checking advisory: {advisory['name']}")

                    if advisory['sheet_link'] in self.no_access_links:
                        long_overdue.append({
                            'name': advisory['name'],
                            'last_updated': self.NO_ACCESS
                        })
                        print(f"  -> {self.NO_ACCESS}")
                        continue

                    # Get sheet last modified date
                    last_modified = self.get_sheet_last_modified_date(advisory['sheet_link'], smallcase_name=advisory['name'])

                    if last_modified:
                        print(f"  Last modified: {last_modified.strftime('%Y-%m-%d')}")

                        # Check if recently updated (last 2 days)
                        if last_modified >= two_days_ago:
                            recently_updated.append({
                                'name': advisory['name'],
                                'last_updated': last_modified.strftime('%Y-%m-%d')
                            })
                            print(f"  -> Recently updated")
                        
                        # Check if long overdue (older than 4 weeks)
                        elif last_modified <= four_weeks_ago:
                            long_overdue.append({
                                'name': advisory['name'],
                                'last_updated': last_modified.strftime('%Y-%m-%d')
                            })
                            print(f"  -> Long overdue")
                        else:
                            print(f"  -> Normal (updated within 4 weeks)")
                    else:
                        print(f"  -> Could not get last modified date")
                        stored_date_str = advisory.get('sheet_last_updated', '')
                        if stored_date_str:
                            try:
                                last_modified_stored = datetime.strptime(stored_date_str, '%Y-%m-%d')
                                print(f"  -> Using stored date from Sheet1: {stored_date_str}")
                                if last_modified_stored >= two_days_ago:
                                    recently_updated.append({
                                        'name': advisory['name'],
                                        'last_updated': stored_date_str
                                    })
                                    print(f"  -> Recently updated (from stored date)")
                                elif last_modified_stored <= four_weeks_ago:
                                    long_overdue.append({
                                        'name': advisory['name'],
                                        'last_updated': stored_date_str
                                    })
                                    print(f"  -> Long overdue (from stored date)")
                                else:
                                    print(f"  -> Normal (updated within 4 weeks, from stored date)")
                            except Exception:
                                long_overdue.append({
                                    'name': advisory['name'],
                                    'last_updated': 'Unknown'
                                })
                        else:
                            long_overdue.append({
                                'name': advisory['name'],
                                'last_updated': 'Unknown'
                            })
            
            print(f"Advisory processing complete:")
            print(f"  - Recently updated: {len(recently_updated)}")
            print(f"  - Long overdue: {len(long_overdue)}")
            
            return recently_updated, long_overdue
            
        except Exception as e:
            print(f"Error processing advisory sheets: {e}")
            return [], []

    def update_sheet1_advisory_dates(self, advisory_metadata: Dict[str, datetime]) -> None:
        """Update Sheet1 with advisory sheet last modified dates"""
        try:
            if not self.gc or not advisory_metadata:
                return
            
            spreadsheet = self.get_input_spreadsheet()
            if not spreadsheet:
                return
            sheet1 = spreadsheet.worksheet("Sheet1")
            
            # Get all records and headers
            records = sheet1.get_all_records()
            headers = sheet1.row_values(1)
            
            # Find Sheet Last Updated column
            sheet_updated_col = None
            for i, header in enumerate(headers):
                if header.strip() == 'Sheet Last Updated':
                    sheet_updated_col = i + 1
                    break
            
            if not sheet_updated_col:
                print("Sheet Last Updated column not found")
                return
            
            # Prepare batch updates for advisory last modified dates
            updates = []
            update_count = 0
            
            for i, record in enumerate(records):
                entry_type = record.get('Type', '').strip().lower()
                name = record.get('Name', '').strip()
                
                if entry_type == 'advisory' and name in advisory_metadata:
                    last_modified = advisory_metadata[name]
                    modified_date = last_modified.strftime('%Y-%m-%d')
                    row_num = i + 2  # +2 because records starts from row 2
                    col_letter = chr(ord('A') + sheet_updated_col - 1)
                    
                    updates.append({
                        'range': f'{col_letter}{row_num}',
                        'values': [[modified_date]]
                    })
                    print(f"Prepared Advisory Sheet Last Updated for {name}: {modified_date}")
                    update_count += 1
            
            # Execute batch update
            if updates:
                sheet1.batch_update(updates)
                print(f"Successfully updated {update_count} Advisory Sheet Last Updated dates")
            
        except Exception as e:
            print(f"Error updating Sheet1 advisory dates: {e}")

    def filter_smallcases(self, smallcases: List[Dict]) -> List[Dict]:
        """Filter smallcases to only include those in the Google Sheets list"""
        if not self.smallcase_data:
            print("No smallcase data loaded from Google Sheets")
            return []
        
        # Create a lookup set of smallcase names from Google Sheets (case-insensitive)
        allowed_names = {sc_data['name'].lower() for sc_data in self.smallcase_data if sc_data['name']}
        
        filtered = []
        for sc in smallcases:
            sc_name_lower = sc['name'].lower()
            # Check if this smallcase name exactly matches any in our Google Sheets list (case-insensitive)
            if sc_name_lower in allowed_names:
                filtered.append(sc)
        
        print(f"Filtered from {len(smallcases)} to {len(filtered)} smallcases based on Google Sheets list")
        return filtered

    def fetch_smallcases(self) -> List[Dict]:
        """Fetch smallcase data from the website using Playwright (with fallback)"""
        try:
            print(f"Fetching data from: {self.url}")
            print("Attempting to use Playwright to render JavaScript content...")

            # Load the last timestamp from JSON file
            last_timestamp = None
            if os.path.exists(self.data_file):
                try:
                    with open(self.data_file, 'r') as f:
                        data = json.load(f)
                        timestamp_str = data.get('timestamp')
                        if timestamp_str:
                            last_timestamp = datetime.fromisoformat(timestamp_str)
                            print(f"Last timestamp from file: {last_timestamp}")
                except Exception as e:
                    print(f"Error reading timestamp: {e}")

            try:
                with sync_playwright() as p:
                    # Launch browser in headless mode
                    chromium_path = os.environ.get("PLAYWRIGHT_CHROMIUM_PATH")
                    browser = p.chromium.launch(headless=True, executable_path=chromium_path)
                    page = browser.new_page()

                    # Navigate to the URL
                    print("Loading page...")
                    page.goto(self.url, wait_until="networkidle", timeout=60000)

                    # Wait a bit for initial content
                    print("Waiting for initial content...")
                    page.wait_for_timeout(3000)

                    # Extract smallcases with Load More clicking
                    all_smallcases = []
                    load_more_attempts = 0
                    max_attempts = 50  # Prevent infinite loop
                    found_old_smallcase = False

                    while load_more_attempts < max_attempts and not found_old_smallcase:
                        # Get current page HTML
                        html_content = page.content()

                        # Extract smallcases from current page
                        current_smallcases = self.extract_smallcases_with_dates(html_content)
                        print(f"Extracted {len(current_smallcases)} smallcases from page")

                        # Add new smallcases to our list (avoid duplicates)
                        existing_names = {sc['name'] for sc in all_smallcases}
                        for sc in current_smallcases:
                            if sc['name'] not in existing_names:
                                all_smallcases.append(sc)

                                # Check if this smallcase's date is older than our timestamp
                                if last_timestamp and sc.get('lastRebalanced'):
                                    try:
                                        sc_date = datetime.strptime(sc['lastRebalanced'], '%Y-%m-%d')
                                        if sc_date <= last_timestamp:
                                            print(f"Found smallcase with date <= last timestamp: {sc['name']} ({sc['lastRebalanced']})")
                                            found_old_smallcase = True
                                            break
                                    except:
                                        pass

                        if found_old_smallcase:
                            break

                        # Try to click "Load more" button
                        try:
                            # Look for "Load more" button
                            load_more_button = page.locator('button:has-text("Load more"), button:has-text("load more"), a:has-text("Load more")').first
                            if load_more_button.is_visible(timeout=2000):
                                print(f"Clicking 'Load more' button (attempt {load_more_attempts + 1})...")
                                load_more_button.click()
                                page.wait_for_timeout(2000)  # Wait for new content
                                load_more_attempts += 1
                            else:
                                print("No more 'Load more' button found")
                                break
                        except Exception as e:
                            print(f"Could not find or click 'Load more' button: {e}")
                            break

                    # Close browser
                    browser.close()

                    print(f"Total smallcases extracted: {len(all_smallcases)}")

                    # Filter to only include smallcases newer than last timestamp
                    if last_timestamp:
                        filtered_smallcases = []
                        for sc in all_smallcases:
                            if sc.get('lastRebalanced'):
                                try:
                                    sc_date = datetime.strptime(sc['lastRebalanced'], '%Y-%m-%d')
                                    if sc_date > last_timestamp:
                                        filtered_smallcases.append(sc)
                                except:
                                    # If we can't parse the date, include it
                                    filtered_smallcases.append(sc)
                            else:
                                # If no date, include it
                                filtered_smallcases.append(sc)

                        print(f"Filtered to {len(filtered_smallcases)} smallcases newer than {last_timestamp}")
                        return filtered_smallcases
                    else:
                        return all_smallcases

            except ImportError as ie:
                print(f"Playwright not available: {ie}")
                print("Falling back to requests-based method...")
                return self.fetch_smallcases_fallback()
            except Exception as e:
                print(f"Error with Playwright: {e}")
                print("Falling back to requests-based method...")
                return self.fetch_smallcases_fallback()

        except Exception as e:
            print(f"Error in fetch_smallcases: {e}")
            import traceback
            traceback.print_exc()
            # Fallback to old method
            print("Falling back to requests-based method...")
            return self.fetch_smallcases_fallback()

    def extract_smallcases_with_dates(self, html_content: str) -> List[Dict]:
        """Extract smallcase names AND rebalance dates from HTML"""
        try:
            from bs4 import BeautifulSoup
            soup = BeautifulSoup(html_content, 'html.parser')

            smallcases = []

            # Find all smallcase links (each link contains a complete smallcase card)
            links = soup.find_all('a', href=lambda x: x and '/smallcase/' in x)

            for link in links:
                # Extract name from h3 tag
                name_elem = (link.find('h3', attrs={'data-search-result-title': True})
                             or link.find('h3', class_=lambda x: x and 'SearchResultItemBase-module__title' in x))
                if not name_elem:
                    continue

                name = name_elem.get_text(strip=True)
                if not name or len(name) <= 3:
                    continue

                # Look for rebalance date in StatBox divs within this link
                rebalance_date = ''
                stat_boxes = link.find_all('div', class_=lambda x: x and ('StatBox-module__value' in x or x.endswith('_value')))

                for stat_box in stat_boxes:
                    text = stat_box.get_text(strip=True)
                    # Check if this looks like a date (contains month name or numbers)
                    if any(month in text for month in ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec']):
                        for fmt in ['%d %b, %Y', '%b %d, %Y', '%d %B, %Y', '%B %d, %Y']:
                            try:
                                parsed_date = datetime.strptime(text, fmt)
                                rebalance_date = parsed_date.strftime('%Y-%m-%d')
                                break
                            except:
                                pass
                        if rebalance_date:
                            break

                smallcases.append({
                    'name': name,
                    'lastRebalanced': rebalance_date,
                    'creator': '',
                    'shortDescription': ''
                })

            return smallcases

        except Exception as e:
            print(f"Error extracting smallcases with dates: {e}")
            import traceback
            traceback.print_exc()
            return []

    def extract_from_playwright_page(self, html_content: str) -> List[Dict]:
        """Extract smallcase data from Playwright-rendered page (fallback method)"""
        # This is now a fallback - use extract_smallcases_with_dates instead
        return self.extract_smallcases_with_dates(html_content)

    def fetch_smallcases_fallback(self) -> List[Dict]:
        """Fallback: Try alternative methods to fetch smallcase data"""
        try:
            # Try the API endpoint directly
            api_url = "https://www.smallcase.com/api/discover/all"
            params = {
                'count': 1010,
                'sortBy': 'rebalanceDate',
                'sortOrder': -1
            }
            
            print(f"Trying API endpoint: {api_url}")
            response = self.session.get(api_url, params=params)
            
            if response.status_code == 200:
                print(f"API request returned HTML response (status 200)")
                return self.parse_html_response(response.text)
            else:
                print(f"API request failed with status: {response.status_code}")
                
        except Exception as e:
            print(f"Alternative fetch failed: {e}")
        
        print("All fetch methods failed, returning empty list")
        return []


    def parse_html_response(self, html_content: str) -> List[Dict]:
        """Parse HTML response to extract smallcase data"""
        try:
            print("Starting HTML parsing...")
            
            # Look for the __NEXT_DATA__ script tag which contains all the data
            next_data_start = html_content.find('id="__NEXT_DATA__"')
            if next_data_start != -1:
                print("Found __NEXT_DATA__ script tag")
                # Find the actual JSON content
                json_start = html_content.find('>', next_data_start) + 1
                json_end = html_content.find('</script>', json_start)
                
                if json_end != -1:
                    json_content = html_content[json_start:json_end]
                    print(f"Found __NEXT_DATA__ with length: {len(json_content)}")
                    
                    try:
                        data = json.loads(json_content)
                        extracted_data = self.extract_from_nextjs_data(data)
                        if extracted_data:
                            print(f"Successfully extracted {len(extracted_data)} smallcases from __NEXT_DATA__!")
                            # Debug: Print first few entries
                            for i, sc in enumerate(extracted_data[:3]):
                                print(f"Sample {i+1}: {sc.get('name', 'N/A')} - Last Rebalanced: {sc.get('lastRebalanced', 'N/A')}")
                            return extracted_data
                        else:
                            print("No data extracted from __NEXT_DATA__")
                    except json.JSONDecodeError as e:
                        print(f"Failed to parse __NEXT_DATA__ JSON: {e}")
            else:
                print("No __NEXT_DATA__ script tag found")
            
            # Fallback: Look for script tags with attributes
            script_start = html_content.find('<script ')
            while script_start != -1:
                script_tag_end = html_content.find('>', script_start)
                script_content_start = script_tag_end + 1
                script_end = html_content.find('</script>', script_content_start)
                
                if script_end != -1:
                    script_content = html_content[script_content_start:script_end]
                    
                    # Look for the script that contains our known smallcase names and is large enough
                    if len(script_content) > 500000 and 'Momentum : Growth Stocks Model' in script_content:
                        print(f"Found target script with length: {len(script_content)}")
                        extracted_data = self.extract_json_array_from_script(script_content)
                        if extracted_data:
                            print(f"Successfully extracted {len(extracted_data)} smallcases from script!")
                            return self.normalize_smallcase_data(extracted_data)
                
                script_start = html_content.find('<script ', script_end)
            
            # Final fallback to BeautifulSoup approach
            soup = BeautifulSoup(html_content, 'html.parser')
            return self.extract_known_smallcases(soup)
            
        except Exception as e:
            print(f"Error parsing HTML: {e}")
            return []

    def extract_from_nextjs_data(self, data: dict) -> List[Dict]:
        """Extract smallcase data from Next.js data structure"""
        try:
            print("Analyzing Next.js data structure...")
            
            # Navigate through the Next.js data structure
            if 'props' in data and 'pageProps' in data['props']:
                page_props = data['props']['pageProps']
                print(f"PageProps keys: {list(page_props.keys())}")
                
                # Look for smallcases in various possible locations
                possible_paths = [
                    ['smallcases'],
                    ['data', 'smallcases'],
                    ['initialData', 'smallcases'],
                    ['serverData', 'smallcases'],
                    ['apiData', 'smallcases']
                ]
                
                for path in possible_paths:
                    current = page_props
                    try:
                        for key in path:
                            if key in current:
                                current = current[key]
                            else:
                                break
                        else:
                            # We successfully navigated the full path
                            if isinstance(current, list) and len(current) > 0:
                                print(f"Found {len(current)} smallcases at path: {' -> '.join(path)}")
                                if self.is_valid_smallcase_data(current):
                                    return self.normalize_smallcase_data(current)
                    except (KeyError, TypeError):
                        continue
                
                # If direct paths don't work, recursively search for arrays that look like smallcase data
                smallcases = self.recursive_search_for_smallcases(page_props)
                if smallcases:
                    return smallcases
                    
                # Debug: print some keys to understand the structure
                self.debug_nextjs_structure(page_props)
                
        except Exception as e:
            print(f"Error extracting from Next.js data: {e}")
        
        return []

    def recursive_search_for_smallcases(self, obj, depth=0, max_depth=5) -> List[Dict]:
        """Recursively search for smallcase data in the object"""
        if depth > max_depth:
            return []
            
        if isinstance(obj, list) and len(obj) > 0:
            # Check if this looks like smallcase data
            if self.is_valid_smallcase_data(obj):
                print(f"Found smallcase data array with {len(obj)} items at depth {depth}")
                return self.normalize_smallcase_data(obj)
        
        elif isinstance(obj, dict):
            for key, value in obj.items():
                if key == 'smallcases' or 'smallcase' in key.lower():
                    if isinstance(value, list) and len(value) > 0:
                        if self.is_valid_smallcase_data(value):
                            print(f"Found smallcase data at key '{key}' with {len(value)} items")
                            return self.normalize_smallcase_data(value)
                
                # Recurse into nested objects/arrays
                result = self.recursive_search_for_smallcases(value, depth + 1, max_depth)
                if result:
                    return result
        
        return []

    def debug_nextjs_structure(self, page_props: dict, max_items=5):
        """Debug helper to understand the Next.js structure"""
        print(f"\nDebugging Next.js structure (showing max {max_items} items per level):")
        
        def print_structure(obj, indent=0, max_depth=3):
            if indent > max_depth:
                print("  " * indent + "... (max depth reached)")
                return
                
            if isinstance(obj, dict):
                items = list(obj.items())[:max_items]
                for key, value in items:
                    if isinstance(value, (dict, list)):
                        size_info = f" ({len(value)} items)" if isinstance(value, (dict, list)) else ""
                        print("  " * indent + f"'{key}': {type(value).__name__}{size_info}")
                        if isinstance(value, list) and len(value) > 0:
                            print("  " * (indent + 1) + f"First item type: {type(value[0]).__name__}")
                        print_structure(value, indent + 1, max_depth)
                    else:
                        print("  " * indent + f"'{key}': {type(value).__name__}")
                        
                if len(obj) > max_items:
                    print("  " * indent + f"... and {len(obj) - max_items} more keys")
                    
            elif isinstance(obj, list):
                if len(obj) > 0:
                    print("  " * indent + f"Array[0] type: {type(obj[0]).__name__}")
                    if len(obj) > max_items:
                        print("  " * indent + f"... and {len(obj) - 1} more items")
        
        print_structure(page_props)

    def is_valid_smallcase_data(self, data) -> bool:
        """Check if the data looks like valid smallcase data"""
        if isinstance(data, list) and len(data) > 0:
            first_item = data[0]
            if isinstance(first_item, dict):
                # Check for expected fields
                has_name = 'name' in first_item or ('info' in first_item and 'name' in first_item['info'])
                has_rebalance = 'lastRebalanced' in first_item or ('info' in first_item and 'lastRebalanced' in first_item['info'])
                return has_name or has_rebalance
        return False

    def extract_json_array_from_script(self, script_content: str) -> List[Dict]:
        """Extract the JSON array containing all smallcase data"""
        try:
            # Use regex to find all smallcase objects in the script
            # Pattern matches objects with _id, scid, and info.name structure
            object_pattern = r'\{"_id":"[^"]+","scid":"[^"]+","assetUniverse":"[^"]+","info":\{[^{}]*"name":"[^"]+[^{}]*\}[^{}]*(?:"[^"]*":[^,}]*[,}])*[^{}]*\}'
            
            matches = re.findall(object_pattern, script_content)
            
            smallcases = []
            for match in matches:
                try:
                    obj = json.loads(match)
                    if 'info' in obj and 'name' in obj['info']:
                        smallcases.append(obj)
                except json.JSONDecodeError:
                    continue
            
            if len(smallcases) > 0:
                print(f"Successfully extracted {len(smallcases)} smallcases using regex!")
                return smallcases
            
            # Fallback: try to extract individual objects around known names
            return self.extract_objects_around_known_names(script_content)
            
        except Exception as e:
            print(f"Error extracting JSON array: {e}")
            return []

    def extract_objects_around_known_names(self, script_content: str) -> List[Dict]:
        """Fallback method to extract smallcase objects using regex patterns"""
        try:
            # Use regex to find all smallcase objects in the script content
            object_pattern = r'\{"_id":"[^"]+","scid":"[^"]+","assetUniverse":"[^"]+","info":\{[^{}]*"name":"[^"]+[^{}]*\}[^{}]*\}'
            matches = re.findall(object_pattern, script_content)
            
            smallcases = []
            for match in matches:
                try:
                    obj = json.loads(match)
                    if 'info' in obj and 'name' in obj['info']:
                        smallcases.append(obj)
                except json.JSONDecodeError:
                    continue
            
            if smallcases:
                print(f"Extracted {len(smallcases)} smallcases using regex fallback!")
                
            return smallcases
            
        except Exception as e:
            print(f"Error in regex fallback extraction: {e}")
            return []

    def extract_known_smallcases(self, soup: BeautifulSoup) -> List[Dict]:
        """Final fallback - extract any visible smallcase names from HTML"""
        try:
            # Look for elements that might contain smallcase names
            # This is a last resort fallback if JSON extraction completely fails
            
            # Find all text that might be smallcase titles
            possible_titles = []
            
            # Look for common patterns in smallcase names
            text_content = soup.get_text()
            
            # Split text into lines and look for patterns that look like smallcase names
            lines = text_content.split('\n')
            for line in lines:
                line = line.strip()
                # Look for lines that might be smallcase names (contain keywords like Model, Portfolio, etc.)
                if any(keyword in line for keyword in ['Model', 'Portfolio', 'Theme', 'Quant', 'Fundamental']) and len(line) < 100:
                    possible_titles.append(line)
            
            # Remove duplicates and create smallcase objects
            unique_titles = list(set(possible_titles))  # No limit - get all found titles
            
            found_smallcases = []
            for title in unique_titles:
                if len(title) > 10:  # Filter out very short titles
                    found_smallcases.append({
                        'name': title,
                        'lastRebalanced': '',  # Will be empty for fallback data
                        'creator': 'unknown',
                        'shortDescription': 'Extracted from HTML content (fallback)'
                    })
            
            if found_smallcases:
                print(f"Fallback extraction found {len(found_smallcases)} potential smallcases from HTML")
            
            return found_smallcases
            
        except Exception as e:
            print(f"Error in HTML fallback extraction: {e}")
            return []

    def normalize_smallcase_data(self, data) -> List[Dict]:
        """Normalize smallcase data to a consistent format"""
        normalized = []
        if not isinstance(data, list):
            return normalized
            
        for item in data:
            if isinstance(item, dict):
                if 'info' in item:
                    info = item['info']
                    normalized.append({
                        'name': info.get('name', 'Unknown'),
                        'lastRebalanced': info.get('lastRebalanced', ''),
                        'creator': info.get('creator', ''),
                        'shortDescription': info.get('shortDescription', '')
                    })
                elif 'name' in item:
                    normalized.append({
                        'name': item.get('name', 'Unknown'),
                        'lastRebalanced': item.get('lastRebalanced', ''),
                        'creator': item.get('creator', ''),
                        'shortDescription': item.get('shortDescription', '')
                    })
        return normalized

    def load_previous_top(self) -> Optional[str]:
        """Load the previous top smallcase name from file"""
        if os.path.exists(self.data_file):
            try:
                with open(self.data_file, 'r') as f:
                    data = json.load(f)
                    return data.get('top_smallcase_name')
            except (json.JSONDecodeError, IOError):
                return None
        return None

    def save_current_top(self, top_smallcase_name: str):
        """Save the current top smallcase name to file"""
        data = {
            'top_smallcase_name': top_smallcase_name,
            'timestamp': datetime.now().isoformat()
        }
        try:
            with open(self.data_file, 'w') as f:
                json.dump(data, f, indent=2)
        except IOError as e:
            print(f"Error saving data: {e}")

    def find_new_rebalanced(self, smallcases: List[Dict], previous_top: Optional[str]) -> List[Dict]:
        """Find new rebalanced smallcases since the previous top"""
        if not previous_top:
            # First run, return all available smallcases (sorted by date descending)
            sorted_smallcases = sorted(smallcases, key=lambda x: x.get('lastRebalanced', ''), reverse=True)
            return sorted_smallcases

        # Find the index of the previous top smallcase
        previous_index = None
        for i, sc in enumerate(smallcases):
            if sc['name'] == previous_top:
                previous_index = i
                break

        if previous_index is None:
            # Previous top not found, return all (sorted by date descending)
            print(f"Warning: Previous top smallcase '{previous_top}' not found in current list")
            sorted_smallcases = sorted(smallcases, key=lambda x: x.get('lastRebalanced', ''), reverse=True)
            return sorted_smallcases

        # Return smallcases from index 0 to previous_index (exclusive), sorted by date descending
        new_rebalanced = smallcases[:previous_index]
        sorted_smallcases = sorted(new_rebalanced, key=lambda x: x.get('lastRebalanced', ''), reverse=True)
        return sorted_smallcases

    def check_sheets_update_status(self, smallcases: List[Dict] = None) -> tuple:
        """Check which smallcases have outdated Google Sheets

        If smallcases is None, checks all smallcases from self.smallcase_data (for comprehensive report)
        If smallcases is provided, checks only those from the website fetch (original behavior)
        """
        outdated_sheets = []

        # If no smallcases provided, use all from the Google Sheets list for comprehensive check
        if smallcases is None:
            # Use self.smallcase_data directly with Last Rebalanced and Sheet Last Updated columns
            print("Checking all smallcases from Google Sheets configuration...")

            try:
                # Get the input spreadsheet to access Last Rebalanced and Sheet Last Updated columns
                spreadsheet = self.get_input_spreadsheet()
                if not spreadsheet:
                    return []

                sheet1 = spreadsheet.worksheet("Sheet1")
                records = sheet1.get_all_records()

                for record in records:
                    status = record.get('Status', '').strip().lower()
                    entry_type = record.get('Type', '').strip().lower()

                    # Only check active smallcases
                    if status == 'active' and entry_type == 'smallcase':
                        name = record.get('Name', '').strip()
                        last_rebalanced = record.get('Last Rebalanced', '').strip()
                        sheet_last_updated = record.get('Sheet Last Updated', '').strip()
                        skip_rebalance = record.get('Skip Rebalance', '').strip()

                        # Sheet we cannot open: flag it so the admin can grant access
                        if record.get('Google Sheets File Link', '').strip() in self.no_access_links:
                            outdated_sheets.append({
                                'name': name,
                                'rebalanced_date': last_rebalanced,
                                'sheet_updated_date': self.NO_ACCESS,
                                'no_access': True
                            })
                            continue

                        # Check if sheet is outdated (Sheet Last Updated < Last Rebalanced)
                        if last_rebalanced:
                            try:
                                rebal_date = datetime.strptime(last_rebalanced, '%Y-%m-%d')

                                if not sheet_last_updated:
                                    # Sheet has never been updated — always outdated unless explicitly skipped
                                    should_skip = skip_rebalance == last_rebalanced
                                    if should_skip:
                                        print(f"Skipping {name} - Skip Rebalance date matches Last Rebalanced date ({last_rebalanced})")
                                    if not should_skip:
                                        outdated_sheets.append({
                                            'name': name,
                                            'rebalanced_date': last_rebalanced,
                                            'sheet_updated_date': 'Never'
                                        })
                                else:
                                    sheet_date = datetime.strptime(sheet_last_updated, '%Y-%m-%d')

                                    if sheet_date < rebal_date:
                                        # Check if this rebalance should be skipped
                                        should_skip = False

                                        # Check Skip Rebalance column
                                        if skip_rebalance:
                                            # Skip if the Skip Rebalance date matches the rebalanced date
                                            if skip_rebalance == last_rebalanced:
                                                should_skip = True
                                                print(f"Skipping {name} - Skip Rebalance date matches Last Rebalanced date ({last_rebalanced})")

                                        # Check if sheet was updated within reasonable timeframe before rebalance
                                        if not should_skip:
                                            days_before_rebalance = (rebal_date - sheet_date).days
                                            rebalance_weekday = rebal_date.weekday()  # 0=Monday, 1=Tuesday, ..., 6=Sunday

                                            # If rebalance is on Monday (0), skip if updated Fri/Sat/Sun (within 3 days before)
                                            if rebalance_weekday == 0 and 1 <= days_before_rebalance <= 3:
                                                should_skip = True
                                                print(f"Skipping {name} - Sheet updated {days_before_rebalance} day(s) before Monday rebalance ({sheet_last_updated} -> {last_rebalanced})")
                                            # For any other day (Tue-Sun), skip if updated exactly 1 day before
                                            elif rebalance_weekday != 0 and days_before_rebalance == 1:
                                                should_skip = True
                                                print(f"Skipping {name} - Sheet updated 1 day before rebalance ({sheet_last_updated} -> {last_rebalanced})")

                                        if not should_skip:
                                            outdated_sheets.append({
                                                'name': name,
                                                'rebalanced_date': last_rebalanced,
                                                'sheet_updated_date': sheet_last_updated
                                            })
                            except Exception as e:
                                print(f"Error comparing dates for {name}: {e}")

            except Exception as e:
                print(f"Error checking sheets update status: {e}")

            # Sort by rebalanced date in descending order (most recent first)
            outdated_sheets.sort(key=lambda x: x['rebalanced_date'] or '', reverse=True)
            return outdated_sheets

        # Original behavior: check smallcases from website fetch
        for sc in smallcases:
            # Find corresponding sheet info from Google Sheets data
            sheet_info = None

            # Try exact match first
            for sc_data in self.smallcase_data:
                if sc_data['name'].lower() == sc['name'].lower():
                    sheet_info = sc_data
                    break

            # If no exact match, try substring match (fallback)
            if not sheet_info:
                for sc_data in self.smallcase_data:
                    if sc_data['name'].lower() in sc['name'].lower() or sc['name'].lower() in sc_data['name'].lower():
                        sheet_info = sc_data
                        print(f"⚠️  Using substring match for: {sc['name']} -> {sc_data['name']}")
                        break

            if not sheet_info:
                print(f"❌ No matching sheet info found for: {sc['name']}")

            if sheet_info and sheet_info['sheet_link']:
                # Get sheet last modified date
                sheet_modified_date = self.get_sheet_last_modified_date(sheet_info['sheet_link'], smallcase_name=sheet_info.get('name', sc['name']))

                if sheet_modified_date and sc['lastRebalanced']:
                    try:
                        # Parse rebalanced date
                        rebalanced_date_str = sc['lastRebalanced'].split('T')[0]
                        rebalanced_date = datetime.strptime(rebalanced_date_str, '%Y-%m-%d')

                        # Compare dates (sheet should be updated after rebalance)
                        if sheet_modified_date.date() < rebalanced_date.date():
                            # Check if this rebalance should be skipped based on Skip Rebalance column
                            skip_rebalance_date = sheet_info.get('skip_rebalance', '').strip()
                            should_skip = False

                            if skip_rebalance_date:
                                try:
                                    # Parse skip rebalance date and compare with rebalanced date
                                    if skip_rebalance_date == rebalanced_date_str:
                                        should_skip = True
                                        print(f"Skipping outdated sheet notification for {sc['name']} - Skip Rebalance date matches Last Rebalanced date ({rebalanced_date_str})")
                                except Exception as e:
                                    print(f"Error parsing Skip Rebalance date for {sc['name']}: {e}")

                            # Check if sheet was updated within reasonable timeframe before rebalance
                            if not should_skip:
                                days_before_rebalance = (rebalanced_date - sheet_modified_date.date()).days
                                rebalance_weekday = rebalanced_date.weekday()  # 0=Monday, 1=Tuesday, ..., 6=Sunday

                                # If rebalance is on Monday (0), skip if updated Fri/Sat/Sun (within 3 days before)
                                if rebalance_weekday == 0 and 1 <= days_before_rebalance <= 3:
                                    should_skip = True
                                    print(f"Skipping {sc['name']} - Sheet updated {days_before_rebalance} day(s) before Monday rebalance ({sheet_modified_date.strftime('%Y-%m-%d')} -> {rebalanced_date_str})")
                                # For any other day (Tue-Sun), skip if updated exactly 1 day before
                                elif rebalance_weekday != 0 and days_before_rebalance == 1:
                                    should_skip = True
                                    print(f"Skipping {sc['name']} - Sheet updated 1 day before rebalance ({sheet_modified_date.strftime('%Y-%m-%d')} -> {rebalanced_date_str})")

                            # Only add to outdated_sheets if not marked to skip
                            if not should_skip:
                                outdated_sheets.append({
                                    'name': sc['name'],
                                    'rebalanced_date': rebalanced_date_str,
                                    'sheet_updated_date': sheet_modified_date.strftime('%Y-%m-%d')
                                })
                    except Exception as e:
                        print(f"Error comparing dates for {sc['name']}: {e}")
                elif not sheet_modified_date:
                    print(f"⚠️  Could not get sheet modified date for: {sc['name']}")
                elif not sc['lastRebalanced']:
                    print(f"⚠️  No lastRebalanced date for: {sc['name']}")

        # Sort by rebalanced date in descending order (most recent first)
        outdated_sheets.sort(key=lambda x: datetime.strptime(x['rebalanced_date'], '%Y-%m-%d'), reverse=True)
        return outdated_sheets

    def update_rebalance_report_sheet(self, new_rebalanced: List[Dict], outdated_sheets: List[Dict],
                                      recently_updated_advisory: List[Dict], long_overdue_advisory: List[Dict]) -> bool:
        """Clear the report Google Sheet and rewrite the first 4 email sections into it.

        The "(with date)" sections are email-only and are intentionally not written here.
        """
        try:
            if not self.gc:
                print("Google Sheets client not initialized; skipping report sheet update")
                return False

            # Only written on a successful run, so a failed run leaves the previous info (and
            # previous "Last run" time) in the sheet
            rows = [["Last run:", datetime.now().strftime("%Y-%m-%d %H:%M")], ["", ""]]

            def add_section(title, items, empty_msg):
                rows.append([title, ""])
                if items:
                    rows.extend(items)
                else:
                    rows.append([empty_msg, ""])
                rows.append(["", ""])

            rebalanced_rows = []
            for i, sc in enumerate(new_rebalanced or [], 1):
                rebalanced_date = (sc.get('lastRebalanced') or '').split('T')[0] or "Unknown"
                rebalanced_rows.append([f"{i}. {sc['name']}", rebalanced_date])
            add_section("Rebalanced Smallcase:", rebalanced_rows,
                        "No new rebalanced smallcases since last run.")

            recent_rows = [[f"{i}. {a['name']}", str(a['last_updated'])]
                           for i, a in enumerate(recently_updated_advisory or [], 1)]
            add_section("Recently updated Advisory:", recent_rows,
                        "No advisory sheets updated recently.")

            outdated_rows = [[f"{i}. {s['name']}", self.NO_ACCESS if s.get('no_access') else s['rebalanced_date']]
                             for i, s in enumerate(outdated_sheets or [], 1)]
            add_section("Smallcase sheet yet to be updated:", outdated_rows,
                        "All smallcase sheets are up to date.")

            overdue_rows = [[f"{i}. {a['name']}", self.NO_ACCESS if a['last_updated'] == self.NO_ACCESS else ""]
                            for i, a in enumerate(long_overdue_advisory or [], 1)]
            add_section("Advisory sheet not updated from long time:", overdue_rows,
                        "All advisory sheets have been updated within the last 4 weeks.")

            spreadsheet = self.gc.open_by_url(self.rebalance_report_sheet)
            sheet = spreadsheet.sheet1
            sheet.clear()
            sheet.update(values=rows, range_name=f'A1:B{len(rows)}')
            print(f"Updated report sheet '{spreadsheet.title}' with {len(rows)} rows")
            return True
        except Exception as e:
            print(f"Error updating report sheet: {e}")
            return False

    def format_message_content(self, new_rebalanced: List[Dict], outdated_sheets: List[Dict], 
                              recently_updated_advisory: List[Dict], long_overdue_advisory: List[Dict]) -> tuple:
        """Format the email subject and body with all sections"""
        current_date = datetime.now().strftime("%Y-%m-%d")
        subject = f"Rebalanced smallcase: {current_date}"
        
        message_parts = []
        
        # 1. Rebalanced Smallcase section
        message_parts.append("Rebalanced Smallcase:")
        message_parts.append("")  # Empty line after header
        if new_rebalanced:
            for i, sc in enumerate(new_rebalanced, 1):
                rebalanced_date = "Unknown"
                if sc['lastRebalanced']:
                    try:
                        date_part = sc['lastRebalanced'].split('T')[0]
                        rebalanced_date = date_part
                    except:
                        rebalanced_date = "Unknown"
                message_parts.append(f"{i}. {sc['name']} ({rebalanced_date})")
        else:
            message_parts.append("No new rebalanced smallcases since last run.")
        
        message_parts.append("")  # Empty line between sections
        
        # 2. Recently updated Advisory section
        message_parts.append("Recently updated Advisory:")
        message_parts.append("")  # Empty line after header
        if recently_updated_advisory:
            for i, advisory in enumerate(recently_updated_advisory, 1):
                message_parts.append(f"{i}. {advisory['name']} ({advisory['last_updated']})")
        else:
            message_parts.append("No advisory sheets updated recently.")
        
        message_parts.append("")  # Empty line between sections
        
        # 3. Smallcase sheet yet to be updated section (without sheet updated dates)
        message_parts.append("Smallcase sheet yet to be updated:")
        message_parts.append("")  # Empty line after header
        if outdated_sheets:
            for i, sheet in enumerate(outdated_sheets, 1):
                if sheet.get('no_access'):
                    message_parts.append(f"{i}. {sheet['name']} ({self.NO_ACCESS})")
                else:
                    message_parts.append(f"{i}. {sheet['name']} (Rebalance: {sheet['rebalanced_date']})")
        else:
            message_parts.append("All smallcase sheets are up to date.")
        
        message_parts.append("")  # Empty line between sections
        
        # 4. Advisory sheet not updated from long time section
        message_parts.append("Advisory sheet not updated from long time:")
        message_parts.append("")  # Empty line after header
        if long_overdue_advisory:
            for i, advisory in enumerate(long_overdue_advisory, 1):
                if advisory['last_updated'] == self.NO_ACCESS:
                    message_parts.append(f"{i}. {advisory['name']} ({self.NO_ACCESS})")
                else:
                    message_parts.append(f"{i}. {advisory['name']}")
        else:
            message_parts.append("All advisory sheets have been updated within the last 4 weeks.")
        
        message_parts.append("")  # Empty line between sections
        
        # 5. Smallcase sheet yet to be updated section with detailed dates
        message_parts.append("Smallcase sheet yet to be updated (with date):")
        message_parts.append("")  # Empty line after header
        if outdated_sheets:
            for i, sheet in enumerate(outdated_sheets, 1):
                message_parts.append(f"{i}. {sheet['name']} (Rebalance: {sheet['rebalanced_date'] or 'Unknown'}, Updated: {sheet['sheet_updated_date']})")
        else:
            message_parts.append("All smallcase sheets are up to date.")
        
        message_parts.append("")  # Empty line between sections
        
        # 6. Advisory sheet not updated from long time section with dates
        message_parts.append("Advisory sheet not updated from long time (with date):")
        message_parts.append("")  # Empty line after header
        if long_overdue_advisory:
            for i, advisory in enumerate(long_overdue_advisory, 1):
                message_parts.append(f"{i}. {advisory['name']} (Updated: {advisory['last_updated']})")
        else:
            message_parts.append("All advisory sheets have been updated within the last 4 weeks.")
        
        message = "\n".join(message_parts)
        return subject, message

    def send_email(self, subject: str, message: str) -> bool:
        """Send email using AWS SES"""
        if not self.sender_email or not self.recipient_emails:
            print("Error: Email addresses not configured. Set SENDER_EMAIL and RECIPIENT_EMAIL environment variables.")
            return False
        
        try:
            command = [
                "mailx",
                "-s", subject,
                "-r", self.sender_email,
                *self.recipient_emails
            ]
            subprocess.run(
                command,
                input=message,
                text=True,
                capture_output=True,
                check=True
            )

            print("Email sent successfully via mailx")
            return True

        except subprocess.CalledProcessError as e:
            print(f"Error sending email via mailx: {e.stderr}")
            return False
        except FileNotFoundError:
            print("Error sending email: 'mailx' command not found on this system")
            return False
        except Exception as e:
            print(f"Unexpected error sending email: {e}")
            return False

    def notify_failure(self, reason: str, details: str = "") -> bool:
        """Email the reason a run stopped early or crashed, plus the relevant log lines"""
        current_date = datetime.now().strftime("%Y-%m-%d")
        subject = f"Rebalanced smallcase: {current_date} - RUN INCOMPLETE"
        body = f"The smallcase tracker did not complete its run.\n\nReason: {reason}\n"
        if details:
            body += f"\n{details}\n"
        body += f"\nRelevant log:\n{'-' * 60}\n{relevant_log()}\n"
        return self.send_email(subject, body)

    def run(self):
        """Main execution function; emails the failure reason if the run stops early or crashes"""
        try:
            reason = self._run_impl()
        except Exception as e:
            print(f"Unhandled error: {e}")
            traceback.print_exc()
            self.notify_failure(f"Unhandled error: {type(e).__name__}: {e}", traceback.format_exc())
            raise
        if reason:
            self.notify_failure(reason)

    def _run_impl(self):
        """Run the tracker; returns a reason string if it stopped early, else None"""
        print("Fetching latest smallcase data...")
        
        # Check if Google Sheets client is initialized
        if not self.gc:
            print("Google Sheets client not initialized. Exiting.")
            return "Google Sheets client could not be initialized"
        
        if not self.smallcase_data:
            print("No smallcase data loaded from Google Sheets. Exiting.")
            return "No smallcase data could be loaded from the smallcase_list Google Sheet"
        
        # Fetch current smallcases
        smallcases = self.fetch_smallcases()
        if not smallcases:
            print("No smallcase information found. Exiting.")
            return "No smallcases were found on smallcase.com (0 extracted or none newer than the last run)"
        
        print(f"Found {len(smallcases)} smallcases")
        
        # Filter smallcases based on the Google Sheets list
        smallcases = self.filter_smallcases(smallcases)
        if not smallcases:
            print("No smallcases match the Google Sheets list. Exiting.")
            return "None of the fetched smallcases match the smallcase_list Google Sheet"
        
        # Update Sheet1 columns with latest data
        print("Updating Sheet1 columns...")
        self.update_sheet1_columns(smallcases)
        
        # Process all individual sheets and update Sheet2
        print("Processing individual sheets data...")
        self.process_all_sheets_data()
        
        # Process advisory sheets
        print("Processing advisory sheets...")
        recently_updated_advisory, long_overdue_advisory = self.process_advisory_sheets()
        
        # Update Sheet1 with advisory dates
        advisory_metadata = {}
        for advisory in self.advisory_data:
            if advisory['sheet_link']:
                last_modified = self.get_sheet_last_modified_date(advisory['sheet_link'], smallcase_name=advisory['name'])
                if last_modified:
                    advisory_metadata[advisory['name']] = last_modified

        if advisory_metadata:
            print("Updating Sheet1 with advisory dates...")
            self.update_sheet1_advisory_dates(advisory_metadata)
        
        # Load previous top smallcase
        previous_top = self.load_previous_top()
        
        if previous_top:
            print(f"Previous top smallcase: {previous_top}")
        else:
            print("First run - no previous data found")
        
        # Find new rebalanced smallcases
        new_rebalanced = self.find_new_rebalanced(smallcases, previous_top)
        
        # Check which sheets need updating - pass None to check ALL smallcases from Google Sheets list
        print("Checking Google Sheets update status...")
        outdated_sheets = self.check_sheets_update_status(None)
        
        # Overwrite the report Google Sheet with the first 4 sections
        self.update_rebalance_report_sheet(new_rebalanced, outdated_sheets,
                                           recently_updated_advisory, long_overdue_advisory)

        # Format and send email
        subject, message = self.format_message_content(new_rebalanced, outdated_sheets, 
                                                      recently_updated_advisory, long_overdue_advisory)
        email_sent = self.send_email(subject, message)
        
        if email_sent:
            print("Email notification sent successfully!")
        else:
            print("Failed to send email notification.")
        
        # Also print to console (for logging)
        print("\n" + "=" * 60)
        if new_rebalanced:
            print(f"Found {len(new_rebalanced)} new rebalanced smallcase(s):")
            for sc in new_rebalanced:
                rebalanced_date = "Unknown"
                if sc['lastRebalanced']:
                    try:
                        date_part = sc['lastRebalanced'].split('T')[0]
                        rebalanced_date = date_part
                    except:
                        rebalanced_date = "Unknown"
                print(f"- {sc['name']} ({rebalanced_date})")
        else:
            print("No new rebalanced smallcases since last run.")
        
        if recently_updated_advisory:
            print(f"\nFound {len(recently_updated_advisory)} recently updated advisory sheet(s):")
            for advisory in recently_updated_advisory:
                print(f"- {advisory['name']} (Updated: {advisory['last_updated']})")
        else:
            print("\nNo advisory sheets updated in the last 2 days.")
        
        if outdated_sheets:
            print(f"\nFound {len(outdated_sheets)} smallcase(s) with outdated sheets:")
            for sheet in outdated_sheets:
                print(f"- {sheet['name']} (Rebalanced: {sheet['rebalanced_date']}, sheet updated: {sheet['sheet_updated_date']})")
        else:
            print("\nAll smallcase sheets are up to date.")
        
        if long_overdue_advisory:
            print(f"\nFound {len(long_overdue_advisory)} advisory sheet(s) not updated for long time:")
            for advisory in long_overdue_advisory:
                print(f"- {advisory['name']} (Last updated: {advisory['last_updated']})")
        else:
            print("\nAll advisory sheets have been updated within the last 4 weeks.")
        
        if self.aggregated_data:
            print(f"\nProcessed {len(self.aggregated_data)} unique NSE codes and updated Sheet2")
        
        # Save current top smallcase for next run
        if smallcases:
            current_top = smallcases[0]['name']
            self.save_current_top(current_top)
            print(f"\nSaved current top smallcase: {current_top}")
        
        print("=" * 60)

if __name__ == "__main__":
    sys.stdout = _TeeStream(sys.stdout, _LOG_BUFFER)
    sys.stderr = _TeeStream(sys.stderr, _LOG_BUFFER)
    try:
        tracker = SmallcaseEmailTracker()
    except Exception as e:
        traceback.print_exc()
        send_failure_email_from_config(
            os.path.join(os.path.dirname(os.path.abspath(__file__)), "config.json"),
            f"Rebalanced smallcase: {datetime.now().strftime('%Y-%m-%d')} - RUN INCOMPLETE",
            f"The smallcase tracker failed to start.\n\nReason: {type(e).__name__}: {e}\n\n"
            f"Relevant log:\n{'-' * 60}\n{relevant_log()}\n")
        raise
    tracker.run()
