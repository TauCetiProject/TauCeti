/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.FourierCharDeriv
import TauCeti.MeasureTheory.Function.L1Space.CenteredMoment

/-!
# Fourier transforms with an integrable first moment

On a finite-dimensional real inner-product space, let `g` be a function, with values in a complex
normed space, whose first moment `ξ ↦ ‖ξ‖ ‖g ξ‖` is integrable.

* The inverse Fourier integral `𝓕⁻ g` changes by at most `2π ‖x - y‖ ∫ ‖ξ‖ ‖g ξ‖` between `x`
  and `y`, since the phase `ξ ↦ 𝐞 ⟪ξ, x⟫` changes by at most `2π ‖ξ‖ ‖x - y‖`. When `g` is not
  integrable both sides are still meaningful: `𝓕⁻ g = 0`.
* If `g = 𝓕 f` is a Fourier transform, then `g` is integrable: `𝓕 f` is continuous for integrable
  `f`, hence integrable near `0`, and away from `0` its first moment controls it. So the Fourier
  inversion formula `𝓕⁻ (𝓕 f) = f` holds for every continuous integrable `f` whose Fourier
  transform has an integrable first moment.

These are the analytic inputs of Barron's approximation bounds: see A. R. Barron, *Universal
approximation bounds for superpositions of a sigmoidal function*, IEEE Trans. Inform. Theory 39
(1993), 930–945, and M. Telgarsky, *Deep learning theory lecture notes* (2021), §3.

## Main results

* `Real.integrable_fourier_of_integrable_norm_mul`: `𝓕 f` is integrable when its first moment is.
* `Continuous.fourierInv_fourier_eq_of_integrable_norm_mul`: Fourier inversion for a continuous
  integrable function whose Fourier transform has an integrable first moment.
* `Real.norm_fourierInv_sub_fourierInv_le`:
  `‖𝓕⁻ g x - 𝓕⁻ g y‖ ≤ 2π ‖x - y‖ ∫ ‖ξ‖ ‖g ξ‖`.
-/

public section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace Real

/-- If the first moment `ξ ↦ ‖ξ‖ ‖𝓕 f ξ‖` of a Fourier transform is integrable, then so is
`𝓕 f`. (If `f` itself is not integrable, then `𝓕 f = 0`.) -/
theorem integrable_fourier_of_integrable_norm_mul {f : V → E}
    (hf : Integrable fun ξ ↦ ‖ξ‖ * ‖𝓕 f ξ‖) : Integrable (𝓕 f) := by
  by_cases hfi : Integrable f
  swap
  · rw [fourier_eq_zero_of_not_integrable hfi]
    exact integrable_zero _ _ _
  exact (hfi.continuous_fourier.locallyIntegrable 0).integrable_of_integrable_dist_mul_norm
    hfi.continuous_fourier.aestronglyMeasurable (by simpa using hf)

/-- The inverse Fourier integral of a function `g` with integrable first moment
`ξ ↦ ‖ξ‖ ‖g ξ‖` satisfies `‖𝓕⁻ g x - 𝓕⁻ g y‖ ≤ 2π ‖x - y‖ ∫ ‖ξ‖ ‖g ξ‖`. (If `g` itself is not
integrable, then `𝓕⁻ g = 0` and the bound is trivial.) -/
theorem norm_fourierInv_sub_fourierInv_le {g : V → E} (hg : Integrable fun ξ ↦ ‖ξ‖ * ‖g ξ‖)
    (x y : V) : ‖𝓕⁻ g x - 𝓕⁻ g y‖ ≤ 2 * π * ‖x - y‖ * ∫ ξ, ‖ξ‖ * ‖g ξ‖ := by
  by_cases hgi : Integrable g
  swap
  · rw [fourierInv_eq_zero_of_not_integrable hgi, Pi.zero_apply, Pi.zero_apply, sub_zero,
      norm_zero]
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)
  rw [fourierInv_eq, fourierInv_eq,
    ← integral_sub (hgi.fourierChar_smul (by fun_prop)) (hgi.fourierChar_smul (by fun_prop)),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hg.const_mul _) (ae_of_all _ fun ξ ↦ ?_)
  exact (norm_fourierChar_smul_sub_fourierChar_smul_le ξ x y (g ξ)).trans_eq (by ring)

end Real

/-- **Fourier inversion** for a continuous integrable function whose Fourier transform has an
integrable first moment `ξ ↦ ‖ξ‖ ‖𝓕 f ξ‖`: then `𝓕 f` is integrable, and `𝓕⁻ (𝓕 f) = f`. -/
theorem Continuous.fourierInv_fourier_eq_of_integrable_norm_mul [CompleteSpace E] {f : V → E}
    (h : Continuous f) (hf : Integrable f) (hF : Integrable fun ξ ↦ ‖ξ‖ * ‖𝓕 f ξ‖) :
    𝓕⁻ (𝓕 f) = f :=
  h.fourierInv_fourier_eq hf (Real.integrable_fourier_of_integrable_norm_mul hF)
