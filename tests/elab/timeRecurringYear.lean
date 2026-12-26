import Std.Time
open Std.Time Std.Time.TimeZone

/-! Check recurring transitions whose rule year differs from the UTC year. -/

private def nanoOffsets (posix : String) (nanoseconds : List Int) : List (Int × Int) :=
  match parsePosixTz posix (extended := true) with
  | .error _ => []
  | .ok rule =>
    let rules := { (ZoneRules.fixedOffsetZone rule.stdOffset.second) with
      transitionRule := some rule }
    nanoseconds.map fun nanosecond =>
      let tm := Timestamp.ofNanosecondsSinceUnixEpoch (.ofInt nanosecond)
      ((rule.timezoneAt tm).offset.second.val,
        (DateTime.ofTimestamp tm rules).timezone.offset.second.val)

private def offsets (posix : String) (seconds : List Int) : List (Int × Int) :=
  nanoOffsets posix (seconds.map (· * 1000000000))

private def januaryRule : RecurringRule :=
  ⟨"AAA", ⟨3600⟩, some ⟨"BBB", ⟨7200⟩,
    some ⟨.julian ⟨1, by decide +kernel⟩, 0⟩,
    some ⟨.julian ⟨182, by decide +kernel⟩, 0⟩⟩⟩

theorem recurring_year_exact :
    (januaryRule.timezoneAt (Timestamp.ofSecondsSinceUnixEpoch 1704063600)).offset.second.val
      = 7200 := rfl

/-- info: 'recurring_year_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recurring_year_exact

#guard offsets "AAA-1BBB,J1/0,J182/0"
  [1704063599, 1704063600, 1704067199, 1704067200] ==
  [(3600, 3600), (7200, 7200), (7200, 7200), (7200, 7200)]

-- Missing daylight rules use standard time.
#guard offsets "AAA-1" [-1, 0, 1704063600] == [(3600, 3600), (3600, 3600), (3600, 3600)]

-- The southern hemisphere begins January in daylight time and July in standard time.
#guard offsets "AEST-10AEDT,M10.1.0,M4.1.0/3" [1704067200, 1719792000] ==
  [(39600, 39600), (36000, 36000)]

-- Negative Unix timestamps must floor, rather than truncate, fractional seconds.
#guard nanoOffsets "AAA-1BBB,J1/0,J182/0"
  [-31539600000000001, -31539600000000000, -31539599999999999] ==
  [(3600, 3600), (7200, 7200), (7200, 7200)]

-- Zero-based day 365 can name January 1 of the following rule year.
#guard offsets "AAA0BBB,365/0,100/0" [1704067199, 1704067200, 1704067201] ==
  [(0, 0), (3600, 3600), (3600, 3600)]

-- Julian days skip February 29, so J60 is March 1 in a leap year.
#guard offsets "AAA0BBB,J60/0,J61/0" [1709251199, 1709251200, 1709333999, 1709334000] ==
  [(0, 0), (3600, 3600), (3600, 3600), (0, 0)]

def main (args : List String) : IO Unit := do
  let posix := args.headD "AAA-1BBB,J1/0,J182/0"
  for (direct, upper) in nanoOffsets posix ((args.drop 1).map String.toInt!) do
    IO.println s!"{direct}|{upper}"
