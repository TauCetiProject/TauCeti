/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Range

/-!
# Range multisets

The multiset `Multiset.range n = {0, …, n - 1}` is preserved by reversing its elements via
`j ↦ n - 1 - j` (`Multiset.map_sub_range`).
-/

public section

namespace Multiset

/-- Reflecting `{0, …, n - 1}` via `j ↦ n - 1 - j` preserves `Multiset.range n`. -/
theorem map_sub_range (n : ℕ) : (range n).map (n - 1 - ·) = range n := by
  have h := List.reverse_range' (s := 0) (n := n)
  simp only [Nat.zero_add, ← List.range_eq_range'] at h
  rw [← coe_range, map_coe, coe_eq_coe, ← h]
  exact List.reverse_perm _

end Multiset
