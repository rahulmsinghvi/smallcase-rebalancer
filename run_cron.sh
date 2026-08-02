#!/bin/bash
set -e

SCRIPT_DIR="/home/rmahendrakumar/smallcase"
LOG_DIR="$SCRIPT_DIR/logs"
mkdir -p "$LOG_DIR"

cd "$SCRIPT_DIR"
export PLAYWRIGHT_CHROMIUM_PATH=/usr/bin/chromium

LOGFILE="$LOG_DIR/cron_$(date +%Y%m%d_%H%M%S).log"
/usr/bin/python3 smallcase_tracker_email_local.py >> "$LOGFILE" 2>&1
