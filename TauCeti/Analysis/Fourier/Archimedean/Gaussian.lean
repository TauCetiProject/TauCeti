/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Archimedean.SelfDual
import TauCeti.Analysis.Fourier.Archimedean.RealCoordinates
import TauCeti.Analysis.Fourier.CharacterAnnihilator
import TauCeti.Analysis.SpecialFunctions.Gaussian.Reproducing

/-!
# Fourier transforms of Gaussians on `ℂ^n`

Take the standard character `ψ_ℂ` of `ℂ` (`TauCeti.complexTraceChar`) and the product of its
self-dual measures, which are twice Lebesgue measure on `ℂ`. For `ε > 0` the Fourier transform on
`ℂ^n` of the Gaussian `exp (-π ε |w|²)` is integrable. By the affine Gaussian integral
`TauCeti.integral_cexp_neg_sum_mul_norm_sq_add` it is a constant multiple of the Gaussian
`exp (-(4π/ε) |z|²)`.

## Main results

* `TauCeti.integrable_fourierIntegral_complexTraceChar_gaussian`: the transform of
  `exp (-π ε |w|²)` is integrable.
-/

public section

open Complex MeasureTheory Matrix
open scoped ComplexConjugate Real ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- For `ε > 0` the Fourier transform on `ℂ^n` of the Gaussian `exp (-π ε |w|²)`, for the positive
kernel `ψ_ℂ (w · z)` and the product of twice the Lebesgue measures, is integrable. -/
theorem integrable_fourierIntegral_complexTraceChar_gaussian {ε : ℝ} (hε : 0 < ε) :
    Integrable (VectorFourier.fourierIntegral complexTraceChar⁻¹
      (Measure.pi fun _ : ι ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ)
      fun w ↦ cexp (-(π * ε) * ∑ i, (‖w i‖ : ℂ) ^ 2))
      (Measure.pi fun _ ↦ (2 : ℝ≥0∞) • volume) := by
  have ha : ∀ _ : ι, 0 < ((π * ε : ℝ) : ℂ).re := fun _ ↦ by
    rw [ofReal_re]
    positivity
  have hb : ∀ _ : ι, 0 < ((4 * π / ε : ℝ) : ℂ).re := fun _ ↦ by
    rw [ofReal_re]
    positivity
  -- The integrand is an affine Gaussian with linear terms `2πi z · w` and `2πi conj z · conj w`.
  have hkernel (z w : ι → ℂ) :
      complexTraceChar (z ⬝ᵥ w) • cexp (-(π * ε) * ∑ i, (‖w i‖ : ℂ) ^ 2) =
        cexp (-∑ i, ((π * ε : ℝ) : ℂ) * (‖w i‖ : ℂ) ^ 2 + ∑ i, 2 * π * I * z i * w i +
          ∑ i, 2 * π * I * conj (z i) * conj (w i)) := by
    have hre : ((2 * (z ⬝ᵥ w).re : ℝ) : ℂ) = ∑ i, z i * w i + ∑ i, conj (z i) * conj (w i) := by
      rw [← add_conj, dotProduct, map_sum]
      simp only [map_mul]
    rw [Circle.smul_def, smul_eq_mul, complexTraceChar_apply, Real.fourierChar_apply, ← exp_add,
      ofReal_mul, hre]
    simp only [mul_assoc, ← Finset.mul_sum]
    push_cast
    ring_nf
  -- So the transform is a constant multiple of the Gaussian `exp (-(4π/ε) |z|²)`.
  have htransform (z : ι → ℂ) :
      VectorFourier.fourierIntegral complexTraceChar⁻¹
        (Measure.pi fun _ : ι ↦ (2 : ℝ≥0∞) • volume) (dotProductBilin ℂ ℂ)
        (fun w ↦ cexp (-(π * ε) * ∑ i, (‖w i‖ : ℂ) ^ 2)) z =
      (2 : NNReal) ^ Fintype.card ι • ((∏ _i : ι, (π : ℂ) / (π * ε : ℝ)) *
        cexp (-∑ i, ((4 * π / ε : ℝ) : ℂ) * (‖z i‖ : ℂ) ^ 2 + ∑ i, (0 : ι → ℂ) i * z i +
          ∑ i, (0 : ι → ℂ) i * conj (z i))) := by
    rw [VectorFourier.fourierIntegral_inv_dotProductBilin, pi_two_smul_volume_complex,
      integral_smul_nnreal_measure]
    simp only [hkernel]
    rw [integral_cexp_neg_sum_mul_norm_sq_add ha]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.sum_neg_distrib]
    congr 3
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_conj']
    push_cast
    field_simp
    linear_combination 4 * z i * conj (z i) * I_sq
  simp only [funext htransform]
  rw [pi_two_smul_volume_complex]
  exact (((integrable_cexp_neg_sum_mul_norm_sq_add hb 0 0).const_mul _).smul _).smul_measure_nnreal

end TauCeti
