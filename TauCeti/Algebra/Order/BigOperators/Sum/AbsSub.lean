/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Field

/-!
# Pairwise distances in an initial segment

The sum of distances over ordered pairs in `range H` is bounded by `H ^ 3 / 3`.
-/

public section

namespace Finset

/-- The total distance between ordered pairs of the first `H` natural numbers is at most
`H ^ 3 / 3`. -/
theorem sum_range_sum_range_abs_sub_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (H : ℕ) :
    ∑ i ∈ range H, ∑ j ∈ range H, |(i : K) - j| ≤ H ^ 3 / 3 := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hrow : ∑ j ∈ range H, |(H : K) - j| = H * (H + 1) / 2 := by
      have hterm : ∀ j ∈ range H, |(H : K) - j| = H - j := fun j hj ↦
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (mem_range.mp hj).le))
      rw [sum_congr rfl hterm, sum_sub_distrib, sum_range_natCast]
      simp only [sum_const, card_range, nsmul_eq_mul]
      ring
    have hcol : ∑ i ∈ range H, |(i : K) - H| = H * (H + 1) / 2 := by
      simp_rw [abs_sub_comm _ (H : K), hrow]
    simp_rw [sum_range_succ, sum_add_distrib]
    rw [hrow, hcol, sub_self, abs_zero]
    push_cast
    linarith

end Finset
