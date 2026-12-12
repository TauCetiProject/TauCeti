/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Basic.Real.Basic
import Mathlib.Order.Hom.Lattice

/-!
# Scalar multiplication on real vector lattices
-/

public section

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Lattice E] [Module ℝ E] [PosSMulMono ℝ E]

-- In a lattice the absolute value is the supremum of the vector and its negation.
omit [Module ℝ E] [PosSMulMono ℝ E] in
private theorem abs_eq_sup_neg (x : E) : |x| = x ⊔ -x := (rfl)

/-- Absolute value of a scalar multiple in a real lattice-ordered module. -/
theorem abs_smul_lattice (c : ℝ) (x : E) : |c • x| = |c| • |x| := by
  have hnonneg (r : ℝ) (hr : 0 ≤ r) : |r • x| = r • |x| := by
    rcases hr.eq_or_lt with rfl | hr
    · simp only [zero_smul, abs_eq_sup_neg, neg_zero, sup_idem]
    have hs := (OrderIso.smulRight (β := E) hr).map_sup x (-x)
    simp only [OrderIso.smulRight_apply] at hs
    rw [abs_eq_sup_neg (r • x), abs_eq_sup_neg x, hs, smul_neg]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    exact hnonneg c hc
  · rw [abs_of_nonpos hc, ← hnonneg (-c) (neg_nonneg.2 hc), neg_smul, abs_neg]

end TauCeti
