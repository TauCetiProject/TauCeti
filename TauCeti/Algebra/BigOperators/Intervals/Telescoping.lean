/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Order.SuccPred.Int

/-!
# Telescoping sums of backward differences over integer intervals

For a sequence `x : ℤ → G` in an additive commutative group, the backward differences
`x j - x (j - 1)` over `a < j ≤ b` add up to `x b - x a`
(`Finset.sum_Ioc_sub_sub_one`). This is the integer-indexed counterpart of Mathlib's
`Finset.sum_Ico_sub` for sequences indexed by `ℕ`. With `x` the levels of a process indexed by
`ℤ`, the summands are its increments, so a partial sum of increments over a finite window is the
difference of the levels at the two ends of the window.
-/

public section

namespace Finset

/-- **Telescoping over an integer interval.** For `a ≤ b`, the backward differences
`x j - x (j - 1)` over `a < j ≤ b` add up to `x b - x a`. -/
theorem sum_Ioc_sub_sub_one {G : Type*} [AddCommGroup G] (x : ℤ → G) {a b : ℤ} (h : a ≤ b) :
    ∑ j ∈ Ioc a b, (x j - x (j - 1)) = x b - x a := by
  induction b, h using Int.leInduction with
  | base => simp
  | succ b hab ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one hab, sum_insert (by simp), ih, add_sub_cancel_right,
      sub_add_sub_cancel]

end Finset
