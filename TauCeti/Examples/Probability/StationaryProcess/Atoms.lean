/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.StationaryProcess.Periodogram
public import TauCeti.Probability.StationaryProcess.Atoms
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Time averages at and off a spectral line

For the random-phase cosine of frequency `ν ≠ 0`, whose spectral measure has the two atoms `±ν` of
mass `1/2`, the averages modulated at `ν` converge to `(1/2, -i/2)`, of squared norm `1/2`, and
those modulated at any frequency other than `±ν` tend to `0`.

Continuity at `0` cannot be dropped from
`TauCeti.IsInnerStationary.tendsto_average_exp_mul_autocov`: adding to a unit tone an orthonormal
family indexed by time (`TauCeti.Examples.tonePlusNoise`) changes the autocovariance only at lag
`0`, so its averages still tend to `1`, but the spectral measure becomes `0`.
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

/-- A unit tone of frequency `ν` plus an orthonormal family indexed by time and orthogonal to the
tone. -/
def tonePlusNoise (ν t : ℝ) : lp (fun _ : Option ℝ ↦ ℂ) 2 :=
  lp.single 2 none (cexp (2 * π * ν * t * I)) + lp.single 2 (some t) 1

/-- The noise contributes to the inner products only at equal times. -/
theorem inner_tonePlusNoise (ν s t : ℝ) :
    ⟪tonePlusNoise ν s, tonePlusNoise ν t⟫_ℂ =
      cexp (2 * π * ν * (t - s) * I) + if t - s = 0 then 1 else 0 := by
  have h : cexp (2 * π * ν * (t - s) * I) =
      cexp (2 * π * ν * t * I) * starRingEnd ℂ (cexp (2 * π * ν * s * I)) := by
    simp only [← Complex.exp_conj, map_mul, map_ofNat, conj_ofReal, conj_I, ← Complex.exp_add]
    congr 1
    ring
  simp [tonePlusNoise, inner_add_left, inner_add_right, lp.inner_single_left, h, sub_eq_zero,
    Pi.single_apply, eq_comm]

/-- The tone with noise is stationary. -/
theorem isInnerStationary_tonePlusNoise (ν : ℝ) : IsInnerStationary ℂ (tonePlusNoise ν) :=
  isInnerStationary_iff.mpr fun s t ↦ by simp [inner_tonePlusNoise]

/-- The autocovariance of the tone with noise is that of the tone except at lag `0`. -/
theorem autocov_tonePlusNoise (ν τ : ℝ) :
    autocov (tonePlusNoise ν) τ = cexp (2 * π * ν * τ * I) + if τ = 0 then 1 else 0 := by
  simp [autocov_def, inner_tonePlusNoise]

/-- The autocovariance of the tone with noise is not continuous, so its spectral measure is `0`. -/
theorem spectralMeasure_tonePlusNoise (ν : ℝ) : spectralMeasure (tonePlusNoise ν) = 0 := by
  rw [spectralMeasure_def]
  refine bochnerMeasure_eq_zero_of_not fun h ↦ ?_
  have hs : Continuous fun τ : ℝ ↦ autocov (tonePlusNoise ν) (-τ) - cexp (2 * π * ν * ↑(-τ) * I) :=
    h.1.sub (by fun_prop)
  have h0 := congr_fun (hs.ext_on (dense_compl_singleton (0 : ℝ)) continuous_const
    (g := fun _ ↦ 0) fun τ hτ ↦ by simpa [autocov_tonePlusNoise] using hτ) 0
  simp [-autocov_zero, autocov_tonePlusNoise] at h0

/-- The averages of the modulated autocovariance of the tone with noise tend to `1`, although its
spectral measure is `0`: `TauCeti.IsInnerStationary.tendsto_average_exp_mul_autocov` needs
continuity at `0`. -/
theorem tendsto_average_exp_mul_autocov_tonePlusNoise (ν : ℝ) :
    Tendsto (fun T : ℝ ↦ (T : ℂ)⁻¹ *
        ∫ t in (0 : ℝ)..T, cexp (-(2 * π * ν * t * I)) * autocov (tonePlusNoise ν) t)
      atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with T hT
  have h : ∫ t in (0 : ℝ)..T, cexp (-(2 * π * ν * t * I)) * autocov (tonePlusNoise ν) t =
      ∫ _ in (0 : ℝ)..T, (1 : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht _
    simp [autocov_tonePlusNoise, ht, ← Complex.exp_add]
  simp [h, hT]

end TauCeti.Examples
