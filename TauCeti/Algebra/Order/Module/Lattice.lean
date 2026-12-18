/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Module.Field
public import TauCeti.Algebra.Order.Group.Lattice
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Absolute values and scalar multiplication in vector lattices

Absolute value commutes with scalar multiplication over an ordered field.
This shows that principal order ideals are closed under scalar multiplication.
Consequently a finite combination `∑ i, b i • x i` moves by at most `δ • ∑ i, |x i|` when each
coefficient moves by at most `δ`, which lets finitely many coefficient vectors approximate the
suprema of combinations over a bounded coefficient set.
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
    · simp only [zero_smul, abs, neg_zero, sup_idem]
    have hs := (OrderIso.smulRight (β := E) hr).map_sup x (-x)
    simp only [OrderIso.smulRight_apply] at hs
    rw [abs, abs, hs, smul_neg]
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc]
    exact hnonneg c hc
  · rw [abs_of_nonpos hc, ← hnonneg (-c) (neg_nonneg.2 hc), neg_smul, abs_neg]

/-- Perturbing the coefficients of a finite combination by at most `δ` each raises it by at most
`δ` times the sum of the absolute values of the vectors. -/
theorem sum_smul_le_sum_smul_add_smul_sum_abs [IsOrderedAddMonoid E] {ι : Type*} (s : Finset ι) {b c : ι → 𝕜} {δ : 𝕜}
    (hbc : ∀ i ∈ s, |b i - c i| ≤ δ) (x : ι → E) :
    ∑ i ∈ s, b i • x i ≤ ∑ i ∈ s, c i • x i + δ • ∑ i ∈ s, |x i| := by
  rw [← sub_le_iff_le_add', ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  calc b i • x i - c i • x i ≤ |(b i - c i) • x i| := by rw [← sub_smul]; exact le_abs_self _
    _ = |b i - c i| • |x i| := TauCeti.abs_smul _ _
    _ ≤ δ • |x i| := by
      rw [← sub_nonneg, ← sub_smul]
      exact smul_nonneg (sub_nonneg.2 (hbc i hi)) (abs_nonneg _)

end TauCeti
