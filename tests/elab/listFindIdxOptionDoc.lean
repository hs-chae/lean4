import Init.Data.List.Basic

/-! Check both `List.findIdx?` documentation examples. -/

#guard [7, 6, 5, 8, 1, 2, 6].findIdx? (· < 5) == some 4
#guard [7, 6, 5, 8, 1, 2, 6].findIdx? (· < 1) == none

example : [7, 6, 5, 8, 1, 2, 6].findIdx? (· < 5) = some 4 := rfl
example : [7, 6, 5, 8, 1, 2, 6].findIdx? (· < 1) = none := rfl
