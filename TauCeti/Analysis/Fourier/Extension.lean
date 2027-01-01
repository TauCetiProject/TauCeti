/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.Bochner.ComplexExponential

/-!
# A lower bound for the Fourier extension of a measure

For a measure `μ` on a real inner product space `E`, the Fourier extension of `g : E → ℂ` is
Mathlib's `VectorFourier.fourierIntegral 𝐞 μ (-innerₗ E) g`, whose value at `x` is
`∫ ξ, exp (2 π i ⟪x, ξ⟫) * g ξ ∂μ(ξ)`.

## Main results

* `TauCeti.measureReal_div_two_le_norm_fourierIntegral_indicator`: a lower bound for indicators
  of sets on which the phase is nearly constant.

## References

* C. Muscalu, W. Schlag, *Classical and Multilinear Harmonic Analysis*, Vol. I, 2013,
  Section 11.1.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory
open scoped InnerProductSpace FourierTransform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- If the phase `2 π ⟪x, ξ⟫` differs from `φ₀` by at most `π / 3` on a measurable set `S`
of finite measure, then the Fourier extension of the indicator of `S` at `x` has norm at least
`μ.real S / 2`. -/
theorem measureReal_div_two_le_norm_fourierIntegral_indicator [OpensMeasurableSpace E]
    (μ : Measure E) {S : Set E} (hS : MeasurableSet S) (hfin : μ S ≠ ⊤) {φ₀ : ℝ} {x : E}
    (h : ∀ ξ ∈ S, |2 * Real.pi * ⟪x, ξ⟫_ℝ - φ₀| ≤ Real.pi / 3) :
    μ.real S / 2 ≤
      ‖VectorFourier.fourierIntegral 𝐞 μ (-innerₗ E)
        (S.indicator fun _ ↦ (1 : ℂ)) x‖ := by
  have heq :
      VectorFourier.fourierIntegral 𝐞 μ (-innerₗ E) (S.indicator fun _ ↦ (1 : ℂ)) x =
        ∫ ξ in S, Complex.exp ((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) ∂μ := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards with ξ
    by_cases hξ : ξ ∈ S
    · simp [Circle.smul_def, Real.fourierChar_apply, hξ, real_inner_comm ξ x]
    · simp [hξ]
  rw [heq]
  exact measureReal_div_two_le_norm_setIntegral_exp_mul_I hS hfin (by fun_prop) h

end TauCeti
