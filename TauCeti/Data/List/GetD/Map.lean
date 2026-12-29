/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.GetD

/-!
# Entries of a mapped list read with a default

The entry at an index of a mapped list is the image of the entry at that index, for any defaults,
when the index is in range (`List.getD_map_of_lt`). Mathlib's `List.getD_map` makes the same
statement when the default of the mapped list is the image of the default of the source list.
-/

public section

namespace List

variable {α β : Type*}

/-- The entry at an index of a mapped list is the image of the entry at that index, for any
defaults, when the index is in range. -/
theorem getD_map_of_lt {l : List α} {k : ℕ} (hk : k < l.length) (f : α → β) (d : α) (e : β) :
    (l.map f).getD k e = f (l.getD k d) := by
  rw [getD_eq_getElem _ _ (by simpa using hk), getD_eq_getElem _ _ hk]
  simp

end List
