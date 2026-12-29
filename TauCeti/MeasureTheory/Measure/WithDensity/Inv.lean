/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Measures with a reciprocal density

For a function `f` with values in `[0, ∞]`, the integral of `g` with respect to the measure with
density `f⁻¹` is at most the integral of the quotient `g / f`. The function `g` need not be
measurable, and `f` may take the values `0` and `∞`. So a bound on the integrals of the quotients
`g / f`, for `g` in a set of functions, is a bound on the integrals of these functions with respect
to the measure with density `f⁻¹`. If the set contains `1`, it is also a bound on the integral of
`f⁻¹`, which is the mass of this measure.

## Main statements

* `MeasureTheory.lintegral_withDensity_inv_le_lintegral_div`: the integral with respect to the
  measure with density `f⁻¹` is at most the integral of the quotient by `f`.
* `MeasureTheory.lintegral_inv_le_of_forall_lintegral_div_le`: a bound on the integral of `f⁻¹` from
  a bound on the integrals of quotients.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f : α → ℝ≥0∞}

/-- The integral of `g` with respect to the measure with density `f⁻¹` is at most the integral of
`g / f`. The function `g` need not be measurable. -/
theorem lintegral_withDensity_inv_le_lintegral_div (hf : AEMeasurable f μ) (g : α → ℝ≥0∞) :
    ∫⁻ x, g x ∂μ.withDensity (fun x ↦ (f x)⁻¹) ≤ ∫⁻ x, g x / f x ∂μ := by
  have h : (fun x ↦ (f x)⁻¹) =ᵐ[μ] fun x ↦ (hf.mk f x)⁻¹ := hf.ae_eq_mk.fun_comp (·⁻¹)
  rw [withDensity_congr_ae h]
  refine (lintegral_withDensity_le_lintegral_mul μ hf.measurable_mk.inv g).trans_eq ?_
  refine lintegral_congr_ae ?_
  filter_upwards [hf.ae_eq_mk] with x hx
  simp [hx, ENNReal.div_eq_inv_mul]

/-- If the integral of `g / f` is at most `c` for every `g` in a set of functions which contains
`1`, then the integral of `f⁻¹` is at most `c`. -/
theorem lintegral_inv_le_of_forall_lintegral_div_le {𝓔 : Set (α → ℝ≥0∞)} {c : ℝ≥0∞}
    (h_one : 1 ∈ 𝓔) (h : ∀ g ∈ 𝓔, ∫⁻ x, g x / f x ∂μ ≤ c) : ∫⁻ x, (f x)⁻¹ ∂μ ≤ c := by
  simpa using h 1 h_one

end MeasureTheory
