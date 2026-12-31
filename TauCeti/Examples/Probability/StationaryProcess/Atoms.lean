/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.StationaryProcess.Noise
public import TauCeti.Examples.Probability.StationaryProcess.Periodogram
public import TauCeti.Probability.StationaryProcess.Atoms

/-!
# Time averages at and off a spectral line

For the random-phase cosine of frequency `ν ≠ 0`, whose spectral measure has the two atoms `±ν` of
mass `1/2`, the averages modulated at `ν` converge to `(1/2, -i/2)`, of squared norm `1/2`, and
those modulated at any frequency other than `±ν` tend to `0`.

Continuity at `0` cannot be dropped from
`TauCeti.IsInnerStationary.tendsto_average_exp_mul_autocov`: adding to a tone `exp (2πiνt) • z` an
orthonormal family indexed by time (`TauCeti.Examples.addNoise`) changes the autocovariance only at
lag `0`, so its averages still tend to `‖z‖²`, but the spectral measure becomes `0`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Topology
open scoped ENNReal InnerProductSpace

namespace TauCeti.Examples

/-! ### The random-phase cosine -/

/-- For `ν ≠ 0`, the spectral line at `ν` of the random-phase cosine has mass `1/2`. -/
theorem measureReal_spectralMeasure_randomPhaseCosine_singleton {ν : ℝ} (hν : ν ≠ 0) :
    (spectralMeasure (randomPhaseCosine ν)).real {ν} = 1 / 2 := by
  have h : -ν ≠ ν := fun h ↦ hν (by linarith)
  simp [measureReal_def, h]

/-- At its own frequency the averages of the random-phase cosine modulated by `exp (-2πiνt)`
converge to `(1/2, -i/2)`. -/
theorem tendsto_average_exp_smul_randomPhaseCosine {ν : ℝ} (hν : ν ≠ 0) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ • ∫ t in (0 : ℝ)..T, cexp (-(2 * π * ν * t * I)) • randomPhaseCosine ν t)
      atTop (𝓝 !₂[(1 / 2 : ℂ), -I / 2]) := by
  have hX := isInnerStationary_randomPhaseCosine ν
  have hc := (continuous_randomPhaseCosine ν).continuousAt (x := 0)
  have hlim := hX.tendsto_average_exp_smul hc ν
  have hZ (t : ℝ) := hX.inner_spectralIsometry_indicatorConstLp_singleton hc ν t
  -- The limit is determined by its inner products with the family at a zero and a quarter period.
  set Z := hX.spectralIsometry hc _
  have h0 : ⟪Z, randomPhaseCosine ν 0⟫_ℂ = _ := hZ 0
  have h1 : ⟪Z, randomPhaseCosine ν (1 / (4 * ν))⟫_ℂ = _ := hZ _
  have hq : 2 * π * ν * (1 / (4 * ν)) = π / 2 := by field_simp; norm_num
  have hq' : 2 * (π : ℂ) * ν * ((1 / (4 * ν) : ℝ) : ℂ) * I = π / 2 * I := by
    rw [← ofReal_ofNat 2, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul, hq]; push_cast; ring
  rw [measureReal_spectralMeasure_randomPhaseCosine_singleton hν, randomPhaseCosine_apply] at h0 h1
  rw [hq, hq', Complex.exp_pi_div_two_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two] at h1
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply] at h0 h1
  convert hlim using 2
  ext i
  fin_cases i
  · simpa [Complex.conj_ofNat] using (congr(starRingEnd ℂ $h0)).symm
  · simpa [neg_div, div_eq_mul_inv, Complex.conj_ofNat] using (congr(starRingEnd ℂ $h1)).symm

-- The squared norm of the limit is the mass of the atom.
example : ‖(!₂[(1 / 2 : ℂ), -I / 2] : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 / 2 := by
  norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- Off its two spectral lines the averages of the random-phase cosine modulated by
`exp (-2πiξt)` tend to `0`. -/
theorem tendsto_average_exp_smul_randomPhaseCosine_zero {ν ξ : ℝ} (h : ξ ≠ ν) (h' : ξ ≠ -ν) :
    Tendsto (fun T : ℝ ↦
        T⁻¹ • ∫ t in (0 : ℝ)..T, cexp (-(2 * π * ξ * t * I)) • randomPhaseCosine ν t)
      atTop (𝓝 0) := by
  rw [(isInnerStationary_randomPhaseCosine ν).tendsto_average_exp_smul_zero_iff
    (continuous_randomPhaseCosine ν).continuousAt]
  simp [h.symm, h'.symm]

/-! ### A discontinuous family -/

/-- If `X` is stationary and continuous at `0`, the averages of the modulated autocovariance of `X`
with noise tend to the mass of `{ν}` under the spectral measure of `X`. As the spectral measure of
`X` with noise is `0` (`ContinuousAt.spectralMeasure_addNoise`),
`TauCeti.IsInnerStationary.tendsto_average_exp_mul_autocov` needs continuity at `0`. -/
theorem tendsto_average_exp_mul_autocov_addNoise {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {X : ℝ → E} (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (ν : ℝ) :
    Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..T, cexp (-(2 * π * ν * t * I)) * autocov (addNoise X) t)
      atTop (𝓝 ((spectralMeasure X).real {ν})) := by
  refine (hX.tendsto_average_exp_mul_autocov hc ν).congr fun T ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [autocov_addNoise_ae_eq volume X] with t ht _
  rw [ht]

-- For the tone `exp (2πiνt) • z` with noise the averages tend to `‖z‖²`.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ν : ℝ) (z : E) :
    Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, cexp (-(2 * π * ν * t * I)) *
        autocov (addNoise fun t : ℝ ↦ cexp (2 * π * ν * t * I) • z) t)
      atTop (𝓝 ((‖z‖ ^ 2 : ℝ) : ℂ)) := by
  have h := tendsto_average_exp_mul_autocov_addNoise (isInnerStationary_exp_smul ν z)
    (by fun_prop) ν
  simpa [spectralMeasure_exp_smul, measureReal_def] using h

end TauCeti.Examples
