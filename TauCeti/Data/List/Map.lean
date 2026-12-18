/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Basic

/-!
# Subtracting and adding back a constant along a list

If every entry is at least `c`, subtracting `c` and adding it back recovers the list
(`List.map_add_map_sub`), the list counterpart of `Nat.Partition.map_add_map_sub_parts` in
`TauCeti/Combinatorics/Enumerative/Partition/Basic.lean`.
-/

public section

namespace List

/-- If every entry of a list of natural numbers is at least `c`, subtracting `c` from each entry and
adding it back recovers the list. -/
theorem map_add_map_sub {l : List ℕ} {c : ℕ} (h : ∀ a ∈ l, c ≤ a) :
    (l.map (· - c)).map (· + c) = l := by
  rw [map_map]
  exact (map_congr_left fun a ha ↦ Nat.sub_add_cancel (h a ha)).trans (map_id' l)

end List
