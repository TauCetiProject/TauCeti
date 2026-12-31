/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Intervals
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Natural number intervals as lists

`List.filter_finRange_map_val` describes a filtered finite range as a list interval.
The product of a function over the list `List.Ico a b` of natural numbers is its product over the
finite set `Finset.Ico a b` (`List.prod_map_Ico`, and `List.sum_map_Ico` for sums).
-/

public section

namespace List

/-- Filtering `finRange n` to indices in `[a, m)` gives the interval truncated at `n`
after taking values. -/
theorem filter_finRange_map_val (n a m : ℕ) :
    ((finRange n).filter fun j ↦ a ≤ j.val ∧ j.val < m).map Fin.val =
      Ico a (min n m) := by
  rw [← Nat.zero_max a, ← Ico.filter_le, ← Ico.filter_lt, Ico.zero_bot,
    ← map_coe_finRange_eq_range, filter_filter, filter_map]
  simp [Function.comp_def]

/-- The product of `f` over the list `List.Ico a b` is its product over `Finset.Ico a b`. -/
@[to_additive /-- The sum of `f` over the list `List.Ico a b` is its sum over `Finset.Ico a b`. -/]
theorem prod_map_Ico {M : Type*} [CommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ((Ico a b).map f).prod = ∏ k ∈ Finset.Ico a b, f k := by
  rw [← prod_toFinset f (Ico.nodup a b)]
  congr 1
  ext
  simp

end List
