/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Real Gaussian integrals with coordinatewise rates

On `ℝ^κ`, for a finite type `κ`, the Gaussian `e^{-∑ᵢ cᵢ yᵢ²}` with coordinatewise rates `cᵢ` is
the product of the one-dimensional Gaussians `e^{-cᵢ yᵢ²}`. By Fubini
(`MeasureTheory.integral_fintype_prod_volume_eq_prod`) and Mathlib's one-dimensional
`integral_gaussian`, its integral is `∏ᵢ √(π / cᵢ)` (`TauCeti.integral_exp_neg_sum_mul_sq`), and
it is integrable when every rate is positive (`TauCeti.integrable_exp_neg_sum_mul_sq`). Mathlib
records the complex version with linear terms, `integral_cexp_neg_sum_mul_add`.
-/

public section

namespace TauCeti

open MeasureTheory Real

variable {κ : Type*} [Fintype κ]

/-- **The Gaussian integral with coordinatewise rates**:
`∫_{ℝ^κ} e^{-∑ᵢ cᵢ yᵢ²} dy = ∏ᵢ √(π / cᵢ)`. -/
theorem integral_exp_neg_sum_mul_sq (c : κ → ℝ) :
    ∫ y : κ → ℝ, Real.exp (-∑ i, c i * y i ^ 2) = ∏ i, √(π / c i) := by
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum, ← neg_mul]
  rw [integral_fintype_prod_volume_eq_prod (fun i (x : ℝ) ↦ Real.exp (-c i * x ^ 2))]
  simp_rw [integral_gaussian]

/-- The Gaussian `e^{-∑ᵢ cᵢ yᵢ²}` on `ℝ^κ` is integrable when every rate `cᵢ` is positive. -/
theorem integrable_exp_neg_sum_mul_sq {c : κ → ℝ} (hc : ∀ i, 0 < c i) :
    Integrable fun y : κ → ℝ ↦ Real.exp (-∑ i, c i * y i ^ 2) := by
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum, ← neg_mul]
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun i (x : ℝ) ↦ Real.exp (-c i * x ^ 2))
    fun i ↦ integrable_exp_neg_mul_sq (hc i)

end TauCeti
