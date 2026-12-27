/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StationaryProcess.Periodogram
import TauCeti.Analysis.Fourier.Interval

/-!
# The periodogram of a random-phase cosine

The unit vector `(cos(2πνt), sin(2πνt))` in `ℂ²` has autocovariance `cos(2πντ)`. Its two
spectral lines have equal weight. At `ν = 3/2`, observation time `2` and test frequency `1/3`,
we compute the periodogram in two ways: by smoothing these atoms and by resolving the defining
integral into two orthogonal modes. Both give `2295 / (11858 π²)`.
-/

public section

noncomputable section

open Complex MeasureTheory Real
open scoped ENNReal FourierTransform InnerProductSpace

namespace TauCeti.Examples

open HigherPoleTauberian

/-- The random-phase cosine of frequency `ν` in the two-dimensional Hilbert space of its
quadratures. -/
def randomPhaseCosine (ν t : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[Real.cos (2 * π * ν * t), Real.sin (2 * π * ν * t)]

theorem randomPhaseCosine_apply (ν t : ℝ) :
    randomPhaseCosine ν t = !₂[(Real.cos (2 * π * ν * t) : ℂ), (Real.sin (2 * π * ν * t) : ℂ)] :=
  (rfl)

/-- The random-phase cosine is continuous. -/
theorem continuous_randomPhaseCosine (ν : ℝ) : Continuous (randomPhaseCosine ν) := by
  rw [funext (randomPhaseCosine_apply ν)]
  fun_prop

/-- The inner product depends only on the lag, through a cosine. -/
@[simp] theorem inner_randomPhaseCosine (ν s t : ℝ) :
    ⟪randomPhaseCosine ν s, randomPhaseCosine ν t⟫_ℂ = Real.cos (2 * π * ν * (t - s)) := by
  simp [randomPhaseCosine_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    mul_sub, Real.cos_sub, -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The random-phase cosine is stationary. -/
theorem isInnerStationary_randomPhaseCosine (ν : ℝ) :
    IsInnerStationary ℂ (randomPhaseCosine ν) :=
  isInnerStationary_iff.mpr fun s t ↦ by simp

/-- Equal point masses at the two signed frequencies, coincident when `ν = 0`. -/
@[simp] theorem spectralMeasure_randomPhaseCosine (ν : ℝ) :
    spectralMeasure (randomPhaseCosine ν) =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac ν + Measure.dirac (-ν)) := by
  have : IsFiniteMeasure ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac ν + Measure.dirac (-ν))) :=
    Measure.smul_finite _ (by simp)
  symm
  apply Measure.eq_spectralMeasure
  intro τ
  rw [autocov_def, inner_randomPhaseCosine, sub_zero, integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.real_smul,
    ofReal_inv, ofReal_ofNat, ofReal_neg, ofReal_cos, ofReal_mul, Complex.cos, mul_neg,
    neg_mul, div_eq_inv_mul]

/-- The two spectral lines contribute equally weighted translates of the Fejér kernel. -/
@[simp] theorem periodogram_randomPhaseCosine (ν T ξ : ℝ) :
    periodogram (randomPhaseCosine ν) T ξ =
      (squaredSinc (π * T) (ν - ξ) + squaredSinc (π * T) (-ν - ξ)) / 2 := by
  rw [(isInnerStationary_randomPhaseCosine ν).periodogram_eq_integral_squaredSinc
    (continuous_randomPhaseCosine ν).continuousAt, spectralMeasure_randomPhaseCosine,
    integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, div_eq_inv_mul]

private theorem sinc_sq_sum :
    sinc (π * 2 * (3 / 2 - 1 / 3)) ^ 2 + sinc (π * 2 * (-(3 / 2) - 1 / 3)) ^ 2 =
      2295 / (11858 * π ^ 2) := by
  have h₁ : Real.sin (π * 2 * (3 / 2 - 1 / 3)) = √3 / 2 := by
    rw [show π * 2 * (3 / 2 - 1 / 3) = π / 3 + 2 * π by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_three]
  have h₂ : Real.sin (π * 2 * (-(3 / 2) - 1 / 3)) = √3 / 2 := by
    rw [show π * 2 * (-(3 / 2) - 1 / 3) = π / 3 - 2 * π - 2 * π by ring,
      Real.sin_sub_two_pi, Real.sin_sub_two_pi, Real.sin_pi_div_three]
  rw [sinc_of_ne_zero (by positivity), sinc_of_ne_zero (by nlinarith [pi_pos]), h₁, h₂]
  simp only [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  field_simp
  ring

-- From the spectral measure.
example : periodogram (randomPhaseCosine (3 / 2)) 2 (1 / 3) = 2295 / (11858 * π ^ 2) := by
  simp only [periodogram_randomPhaseCosine, squaredSinc_def, mul_div_cancel_left₀ _ pi_ne_zero]
  rw [← sinc_sq_sum]
  ring

/-- The windowed Fourier integral splits into two orthogonal modes, each multiplied by the
Fourier transform of the observation window shifted to its own frequency. -/
theorem intervalIntegral_exp_smul_randomPhaseCosine (ν ξ : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in (0 : ℝ)..T, cexp (-(2 * π * ξ * t * I)) • randomPhaseCosine ν t) =
      𝓕 ((Set.Icc 0 T).indicator (1 : ℝ → ℂ)) (ξ - ν) • !₂[(1 / 2 : ℂ), -I / 2] +
      𝓕 ((Set.Icc 0 T).indicator (1 : ℝ → ℂ)) (ξ - -ν) • !₂[(1 / 2 : ℂ), I / 2] := by
  let e (w t : ℝ) := cexp (↑(-2 * π * t * w) * I)
  have hi (w : ℝ) (v : EuclideanSpace ℂ (Fin 2)) :
      IntervalIntegrable (fun t ↦ e w t • v) volume 0 T := by
    exact Continuous.intervalIntegrable (by unfold e; fun_prop) _ _
  simp only [fourier_indicator_Icc_eq_intervalIntegral hT, Pi.one_apply, smul_eq_mul, mul_one,
    ← intervalIntegral.integral_smul_const]
  rw [← intervalIntegral.integral_add (hi _ _) (hi _ _)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have he (w : ℝ) : e (ξ - w) t = cexp (-(2 * π * ξ * t * I)) * cexp (2 * π * w * t * I) := by
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [he, he, mul_smul, mul_smul, ← smul_add]
  congr 1
  ext i
  fin_cases i <;> simp [randomPhaseCosine_apply, ofReal_cos, ofReal_sin, Complex.cos, Complex.sin]
    <;> ring

-- Directly from the defining integral, without the spectral representation.
example : periodogram (randomPhaseCosine (3 / 2)) 2 (1 / 3) = 2295 / (11858 * π ^ 2) := by
  have horth : ⟪(!₂[(1 / 2 : ℂ), -I / 2] : EuclideanSpace ℂ (Fin 2)), !₂[1 / 2, I / 2]⟫_ℂ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
    ring_nf
    simp
  rw [periodogram_def, intervalIntegral_exp_smul_randomPhaseCosine _ _ (by norm_num),
    norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
  simp only [norm_smul, norm_fourier_indicator_Icc_one (by norm_num : (0 : ℝ) ≤ 2),
    sub_zero, mul_pow, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  rw [← sinc_sq_sum]
  rw [← neg_sub (3 / 2 : ℝ) (1 / 3), ← neg_sub (-(3 / 2) : ℝ) (1 / 3)]
  simp only [mul_neg, Real.sinc_neg]
  simp
  ring

end TauCeti.Examples
