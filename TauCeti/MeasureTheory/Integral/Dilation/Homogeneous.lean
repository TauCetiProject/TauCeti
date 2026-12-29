/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Integrals of homogeneous exponential weights

Haar dilation evaluates the change in an exponential integral when its homogeneous potential
is multiplied by a positive scale. This supplies the scaling step for homogeneous Gamma laws.
-/

public section

open MeasureTheory

namespace MeasureTheory.Measure

/-- Scaling a homogeneous potential by `q ^ a` rescales its exponentially weighted Haar integral.
The other factor has degree `B`; the Jacobian contributes the ambient dimension. No integrability
assumption is needed because the Bochner integral is totalized. -/
theorem integral_homogeneousWeight_scale {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {S H : E → ℝ} {a B : ℝ}
    (hS : ∀ (q : ℝ) (x : E), 0 < q → S (q • x) = q ^ a * S x)
    (hH : ∀ (q : ℝ) (x : E), 0 < q → H (q • x) = q ^ B * H x)
    {q : ℝ} (hq : 0 < q) :
    (∫ x, Real.exp (-(q ^ a) * S x) * H x ∂μ) =
      q ^ (-((Module.finrank ℝ E : ℝ) + B)) * ∫ x, Real.exp (-S x) * H x ∂μ := by
  let D : E → ℝ := fun x ↦ Real.exp (-S x) * H x
  have hleft : ∫ x, D (q • x) ∂μ = q ^ B *
      ∫ x, Real.exp (-(q ^ a) * S x) * H x ∂μ := by
    simp only [D, hS q _ hq, hH q _ hq, neg_mul]
    simp_rw [mul_left_comm (Real.exp _) (q ^ B)]
    rw [integral_const_mul]
  have hqj : |(q ^ Module.finrank ℝ E)⁻¹| = q ^ (-(Module.finrank ℝ E : ℝ)) := by
    rw [abs_inv, abs_pow, abs_of_pos hq, ← Real.rpow_natCast, ← Real.rpow_neg hq.le]
  calc
    _ = (q ^ B)⁻¹ * ∫ x, D (q • x) ∂μ := by
      rw [hleft, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hq _).ne']
    _ = (q ^ B)⁻¹ * (q ^ (-(Module.finrank ℝ E : ℝ)) * ∫ x, D x ∂μ) := by
      rw [μ.integral_comp_smul D q, hqj, smul_eq_mul]
    _ = _ := by
      rw [← Real.rpow_neg hq.le, ← mul_assoc, ← Real.rpow_add hq]
      congr 2
      ring

end MeasureTheory.Measure
