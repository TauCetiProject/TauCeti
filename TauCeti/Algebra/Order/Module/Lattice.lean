/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.Field
public import TauCeti.Algebra.Order.Group.Lattice

/-!
# Absolute values and scalar multiplication in vector lattices

Absolute value commutes with scalar multiplication over an ordered field.
This shows that principal order ideals are closed under scalar multiplication.
-/

public section

namespace TauCeti

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Lattice E] [Module 𝕜 E] [PosSMulMono 𝕜 E]

/-- Absolute value of a scalar multiple in a lattice-ordered module. -/
@[simp]
protected theorem abs_smul (c : 𝕜) (x : E) : |c • x| = |c| • |x| := by
  have hnonneg (r : 𝕜) (hr : 0 ≤ r) : |r • x| = r • |x| := by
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
