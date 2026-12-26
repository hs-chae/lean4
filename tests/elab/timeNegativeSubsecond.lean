import Std.Time
open Std.Time Std.Time.TimeZone

/-! Check transition lookup and `DateTime.ofTimestamp` immediately around negative timestamps. -/

private def localType (offset : Second.Offset) (abbreviation : String) : LocalTimeType :=
  ⟨⟨offset⟩, false, abbreviation, .wall, .ut, "Example/Fixed"⟩

private def singleTransition (second : Second.Offset) (before after : LocalTimeType) : ZoneRules :=
  ⟨before, #[⟨second, after⟩], none⟩

private def around (rules : ZoneRules) (second : Int) : List (Int × String × Int × String) :=
  ([-999999999, -1, 0, 1] : List Int).map fun delta =>
    let timestamp := Timestamp.ofNanosecondsSinceUnixEpoch (.ofInt (second * 1000000000 + delta))
    let zone := rules.timezoneAt timestamp
    let dateTime := DateTime.ofTimestamp timestamp rules
    (zone.offset.second.val, zone.abbreviation,
      dateTime.timezone.offset.second.val, dateTime.timezone.abbreviation)

private def newYork1969 : ZoneRules :=
  singleTransition (-21488400) (localType (-18000) "EST") (localType (-14400) "EDT")

theorem transition_before_exact :
    Transition.findTransitionIndexForTimestamp newYork1969.transitions
      (Timestamp.ofNanosecondsSinceUnixEpoch (-21488400000000001)) = none := by decide +kernel

theorem transition_at_exact :
    Transition.findTransitionIndexForTimestamp newYork1969.transitions
      (Timestamp.ofNanosecondsSinceUnixEpoch (-21488400000000000)) = some 0 := by decide +kernel

/-- info: 'transition_before_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transition_before_exact

/-- info: 'transition_at_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transition_at_exact

#guard around newYork1969 (-21488400) ==
  [(-18000, "EST", -18000, "EST"), (-18000, "EST", -18000, "EST"),
   (-14400, "EDT", -14400, "EDT"), (-14400, "EDT", -14400, "EDT")]

private def newYork1945 : ZoneRules :=
  singleTransition (-769395600) (localType (-14400) "EWT") (localType (-14400) "EPT")

#guard around newYork1945 (-769395600) ==
  [(-14400, "EWT", -14400, "EWT"), (-14400, "EWT", -14400, "EWT"),
   (-14400, "EPT", -14400, "EPT"), (-14400, "EPT", -14400, "EPT")]

#guard Transition.findTransitionIndexForTimestamp #[]
  (Timestamp.ofNanosecondsSinceUnixEpoch (-1)) == none

#guard Transition.findTransitionIndexForTimestamp newYork1969.transitions
  (Timestamp.ofSecondsSinceUnixEpoch (-21488401)) == none

#guard Transition.findTransitionIndexForTimestamp newYork1969.transitions
  (Timestamp.ofSecondsSinceUnixEpoch 100) == some 0

#guard around (singleTransition 100 (localType 0 "OLD") (localType 3600 "NEW")) 100 ==
  [(0, "OLD", 0, "OLD"), (0, "OLD", 0, "OLD"),
   (3600, "NEW", 3600, "NEW"), (3600, "NEW", 3600, "NEW")]

def main (args : List String) : IO Unit := do
  let rules := if args.head? == some "wartime" then newYork1945 else newYork1969
  for value in args.drop 1 do
    let tm := Timestamp.ofNanosecondsSinceUnixEpoch (.ofInt value.toInt!)
    let zone := rules.timezoneAt tm
    let upper := DateTime.ofTimestamp tm rules
    let direct := s!"{zone.offset.second.val}|{zone.abbreviation}"
    let dateTime := s!"{upper.timezone.offset.second.val}|{upper.timezone.abbreviation}"
    IO.println s!"{direct}|{dateTime}"
