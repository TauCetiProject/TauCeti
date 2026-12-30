/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Archimedean.SelfDual
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Complex.Euclidean.DotProduct
import TauCeti.Analysis.Fourier.Archimedean.RealCoordinates
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.Analysis.Fourier.WeilIndex.Signature
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Fourier transforms of Gaussians on `ℂ^n`

Take the standard character `ψ_ℂ` of `ℂ` (`TauCeti.complexTraceChar`) and the product of its
self-dual measures, which are twice Lebesgue measure on `ℂ`. For `ε > 0` the Fourier transform on
`ℂ^n` of the Gaussian `exp (-π ε |w|²)` is integrable. In the real coordinates
`TauCeti.complexToRealPi` it is the transform of a Gaussian on `ℝ^(2n)`
(`TauCeti.fourierIntegral_complexToRealPi`), which is again a Gaussian.

## Main results

* `TauCeti.integrable_fourierIntegral_complexTraceChar_gaussian`: the transform of
  `exp (-π ε |w|²)` is integrable.
-/

public section

open Complex MeasureTheory Filter Matrix
open scoped Real FourierTransform ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- For `ε > 0` the Fourier transform on `ℂ^n` of the Gaussian `exp (-π ε |w|²)`, for the positive
kernel `ψ_ℂ (w · z)` and the product of twice the Lebesgue measures, is integrable. -/
theorem integrable_fourierIntegral_complexTraceChar_gaussian {ε : ℝ} (hε : 0 < ε) :
    Integrable (VectorFourier.fourierIntegral complexTraceChar⁻¹
      (Measure.pi fun _ : ι ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ)
      fun w ↦ cexp (-(π * ε) * ∑ i, (‖w i‖ : ℂ) ^ 2))
      (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) := by
  -- In real coordinates the transform is that of `h`, which is again a Gaussian.
  let h : (ι ⊕ ι → ℝ) → ℂ := fun v ↦ cexp (-(π * (ε / 4 : ℝ)) * ∑ i, (v i : ℂ) ^ 2)
  have hh (w : ι → ℂ) : h ((2 : ℝ) • complexToRealPi ι (star w)) =
      cexp (-(π * ε) * ∑ i, (‖w i‖ : ℂ) ^ 2) := by
    have hsum : ∑ i, (complexToRealPi ι (star w) i : ℂ) ^ 2 = ∑ i, (‖w i‖ : ℂ) ^ 2 := by
      have := sum_complexToRealPi_sq ι (star w)
      simp only [Pi.star_apply, norm_star] at this
      exact_mod_cast this
    simp only [h, Pi.smul_apply, smul_eq_mul, ofReal_mul, mul_pow, ← Finset.mul_sum, hsum]
    congr 1
    push_cast
    ring
  have hreal (u : ι ⊕ ι → ℝ) :
      VectorFourier.fourierIntegral 𝐞⁻¹ volume (dotProductBilin ℝ ℝ) h u =
        (∏ _i : ι ⊕ ι, (π / (π * (ε / 4 : ℝ)) : ℂ) ^ (1 / 2 : ℂ)) *
          cexp (-(4 * π / ε : ℝ) * ∑ i, (u i : ℂ) ^ 2) := by
    have := Real.integral_fourierChar_weightedSumSquares_add_dotProduct_mul 0
      (show 0 < ε / 4 by positivity) u
    simp only [QuadraticMap.weightedSumSquares_apply, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, zero_add, ofReal_zero, mul_zero, zero_mul, sub_zero] at this
    simp only [VectorFourier.fourierIntegral_inv_dotProductBilin, dotProduct_comm u, h,
      Circle.smul_def, smul_eq_mul, this]
    congr 2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    field_simp
  have hF := fourierIntegral_complexToRealPi h
  simp only [hh, hreal] at hF
  have hG := (volume_preserving_complexToRealPi (ι := ι)).integrable_comp_of_integrable
    ((GaussianFourier.integrable_cexp_neg_mul_sum_add (ι := ι ⊕ ι)
      (b := (4 * π / ε : ℝ)) (by rw [ofReal_re]; positivity) 0).const_mul
      (∏ _i : ι ⊕ ι, (π / (π * (ε / 4 : ℝ)) : ℂ) ^ (1 / 2 : ℂ)))
  suffices hvol : Integrable (VectorFourier.fourierIntegral complexTraceChar⁻¹
      (Measure.pi fun _ : ι ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ)
      fun w ↦ cexp (-(π * ε) * ∑ i, (‖w i‖ : ℂ) ^ 2)) by
    convert hvol.smul_measure_nnreal (c := 2 ^ Fintype.card ι) using 1
    exact pi_two_smul_volume_complex
  refine (hG.smul ((2 : ℝ) ^ Fintype.card ι)⁻¹).congr (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.smul_apply, Function.comp_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero, hF]
  exact inv_smul_smul₀ (by positivity) _

end TauCeti
