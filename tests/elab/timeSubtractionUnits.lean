import Std.Time
open Std.Time

/-! Check the units and subtraction operations used in the corrected documentation. -/

#guard ((Duration.ofNanoseconds 2000000).subMilliseconds 1).toNanoseconds.val == 1000000
#guard ((Duration.ofNanoseconds 2000000).subNanoseconds 1).toNanoseconds.val == 1999999
#guard (Timestamp.ofNanosecondsSinceUnixEpoch 1234567890).toMillisecondsSinceUnixEpoch.val == 1234
