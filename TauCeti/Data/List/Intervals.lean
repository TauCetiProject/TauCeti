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
# Products over the lists `List.Ico a b`

The product of a function over the list `List.Ico a b` of natural numbers is its product over the
finite set `Finset.Ico a b` (`List.prod_map_Ico`, and `List.sum_map_Ico` for sums).
-/

public section

namespace List

/-- The product of `f` over the list `List.Ico a b` is its product over `Finset.Ico a b`. -/
@[to_additive /-- The sum of `f` over the list `List.Ico a b` is its sum over `Finset.Ico a b`. -/]
theorem prod_map_Ico {M : Type*} [CommMonoid M] (f : ℕ → M) (a b : ℕ) :
    ((Ico a b).map f).prod = ∏ k ∈ Finset.Ico a b, f k := by
  rw [← prod_toFinset f (Ico.nodup a b)]
  congr 1
  ext
  simp

end List
