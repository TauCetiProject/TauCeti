/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Zero
public import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
/-!
# Triplet calculations for the spectrally positive stable law
For `1 < α < 2`, the triplet of `S₀(α, 1, s_α, m_α)`, its Lévy measure, Laplace exponent and
affine scalings; for `y ≥ 0`, the `Real.expNegRemainder y` integral against the Lévy measure equals
`y ^ α`. -/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-- The Lévy–Khintchine triplet of `S₀(α, 1, s_α, m_α)` for `1 < α < 2`. -/
noncomputable def spectrallyPositiveStableTriplet (α : ℝ) (hα : α ∈ Ioo 1 2) : LevyTriplet :=
  (stableLevyTriplet α 1).mapAffine
    (ne_of_gt (NNReal.coe_pos.2 (stableScale_pos ⟨hα.1, hα.2.le⟩))) (stableLocation α)
/-- The defining equation of the spectrally positive stable Lévy–Khintchine triplet. -/
theorem spectrallyPositiveStableTriplet_def {α : ℝ} (hα : α ∈ Ioo 1 2) :
    spectrallyPositiveStableTriplet α hα = (stableLevyTriplet α 1).mapAffine
        (ne_of_gt (NNReal.coe_pos.2 (stableScale_pos ⟨hα.1, hα.2.le⟩))) (stableLocation α) := (rfl)
/-- `S₀(α, 1, s_α, m_α)` has Lévy–Khintchine triplet `spectrallyPositiveStableTriplet α hα`. -/
theorem hasLevyTriplet_spectrallyPositiveStableTriplet {α : ℝ} (hα : α ∈ Ioo 1 2) :
    HasLevyTriplet (stableMeasure α 1 (stableScale α) (stableLocation α))
      (spectrallyPositiveStableTriplet α hα) := by
  rw [spectrallyPositiveStableTriplet_def hα]
  exact hasLevyTriplet_stableMeasure ⟨by linarith [hα.1], hα.2⟩ (by simp)
    (stableScale_pos ⟨hα.1, hα.2.le⟩).ne' (stableLocation α)
/-- The Lévy measure is `s_α ^ α` times `stableLevyMeasure α 1`. -/
@[simp]
theorem spectrallyPositiveStableTriplet_levyMeasure {α : ℝ} (hα : α ∈ Ioo 1 2) :
    (spectrallyPositiveStableTriplet α hα).levyMeasure =
      ENNReal.ofReal ((stableScale α : ℝ) ^ α) • stableLevyMeasure α 1 := by
  rw [(hasLevyTriplet_spectrallyPositiveStableTriplet hα).levyMeasure_of_stableMeasure]
/-- The Lévy measure of `spectrallyPositiveStableTriplet α hα` is supported on `[0, ∞)`. -/
theorem ae_nonneg_levyMeasure_spectrallyPositiveStableTriplet {α : ℝ} (hα : α ∈ Ioo 1 2) :
    ∀ᵐ r ∂(spectrallyPositiveStableTriplet α hα).levyMeasure, 0 ≤ r := by
  have hα1 : α ∈ Ioc 1 2 := ⟨hα.1, hα.2.le⟩
  have hT := hasLevyTriplet_spectrallyPositiveStableTriplet hα; rw [hT.levyMeasure_of_stableMeasure]
  have hsupp : ∀ᵐ r ∂stableLevyMeasure α 1, 0 ≤ r := by
    filter_upwards [ae_mul_nonpos_stableLevyMeasure (α := α) (β := 1) (t := -1) (by simp) (by
      norm_num)] with r hr
    linarith
  refine (Measure.ae_ennreal_smul_measure_iff ?_).2 hsupp
  have hpos : 0 < (stableScale α : ℝ) ^ α := Real.rpow_pos_of_pos (coe_stableScale_pos hα1) α
  exact (ENNReal.ofReal_pos.mpr hpos).ne'
/-- The Lévy measure of `spectrallyPositiveStableTriplet α hα` has positive mass on `(1, ∞)`. -/
theorem measure_Ioi_one_pos_spectrallyPositiveStableTriplet {α : ℝ} (hα : α ∈ Ioo 1 2) :
    0 < (spectrallyPositiveStableTriplet α hα).levyMeasure (Set.Ioi (1 : ℝ)) := by
  let T := spectrallyPositiveStableTriplet α hα
  have hT := hasLevyTriplet_spectrallyPositiveStableTriplet hα
  have hfin : T.levyMeasure (Set.Ioi (1 : ℝ)) < ∞ := T.measure_Ioi_lt_top one_pos
  have hpos : 0 < T.levyMeasure.real (Set.Ioi (1 : ℝ)) := by
    rw [hT.measureReal_levyMeasure_Ioi_of_stableMeasure (x := (1 : ℝ)) one_pos]
    have hscale : 0 < (stableScale α : ℝ) := coe_stableScale_pos ⟨hα.1, hα.2.le⟩
    have hpow : 0 < ((stableScale α : ℝ) / 1) ^ α := by
      rw [div_one]; exact Real.rpow_pos_of_pos hscale α
    exact mul_pos (mul_pos (stableTailConstant_pos ⟨by linarith [hα.1], hα.2⟩) (by norm_num)) hpow
  exact pos_iff_ne_zero.2 ((measureReal_ne_zero_iff hfin.ne).1 hpos.ne')
/-- The Gaussian variance of `spectrallyPositiveStableTriplet α hα` vanishes. -/
@[simp]
theorem spectrallyPositiveStableTriplet_gaussVar {α : ℝ} (hα : α ∈ Ioo 1 2) :
    (spectrallyPositiveStableTriplet α hα).gaussVar = 0 := by
  rw [spectrallyPositiveStableTriplet_def hα, LevyTriplet.mapAffine_gaussVar,
    stableLevyTriplet_gaussVar, mul_zero]
/-- The Laplace exponent of `spectrallyPositiveStableTriplet α hα` is `y ^ α` for `y ≥ 0`. -/
theorem tripletLogLaplace_spectrallyPositiveStableTriplet {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ}
    (hy : 0 ≤ y) : tripletLogLaplace (spectrallyPositiveStableTriplet α hα) y = y ^ α := by
  have hα1 : α ∈ Ioc 1 2 := ⟨hα.1, hα.2.le⟩
  have hT := hasLevyTriplet_spectrallyPositiveStableTriplet hα
  rw [← hT.logLaplace_eq (ae_nonneg_levyMeasure_spectrallyPositiveStableTriplet hα) hy,
    TauCeti.logLaplace_def]
  exact cgf_id_stableMeasure_stableScale hα1 hy
/-- For `c > 0`, `id` is integrable against the stable Lévy measure over `(c, ∞)`. -/
theorem integrableOn_id_spectrallyPositiveStableTriplet_Ioi {α c : ℝ} (hα : α ∈ Ioo 1 2)
    (hc : 0 < c) : IntegrableOn (fun r : ℝ => r) (Ioi c)
      (spectrallyPositiveStableTriplet α hα).levyMeasure := by
  have hT := hasLevyTriplet_spectrallyPositiveStableTriplet hα
  have hsmall : IntegrableOn (fun x : ℝ => x) (Ioi c) (stableLevyMeasure α 1) :=
    integrableOn_id_stableLevyMeasure_Ioi hα (by simp) hc
  have hscaled : Integrable (fun x : ℝ => x) (ENNReal.ofReal ((stableScale α : ℝ) ^ α) •
    (stableLevyMeasure α 1).restrict (Ioi c)) := hsmall.smul_measure ENNReal.ofReal_ne_top
  rw [IntegrableOn, hT.levyMeasure_of_stableMeasure, Measure.restrict_smul]; exact hscaled
/-- The drift is minus the first moment of the Lévy measure over `(1, ∞)`. -/
theorem spectrallyPositiveStableTriplet_drift_eq {α : ℝ} (hα : α ∈ Ioo 1 2) :
    (spectrallyPositiveStableTriplet α hα).drift =
      -∫ r in Ioi (1 : ℝ), r ∂(spectrallyPositiveStableTriplet α hα).levyMeasure := by
  let T := spectrallyPositiveStableTriplet α hα
  have hrel : Tendsto (fun y : ℝ => tripletLogLaplace T y / y) (𝓝[>] (0 : ℝ)) (𝓝 (-(T.drift + ∫ r in
    Ioi (1 : ℝ), r ∂T.levyMeasure))) := TauCeti.LevyTriplet.tendsto_tripletLogLaplace_div T
    (ae_nonneg_levyMeasure_spectrallyPositiveStableTriplet hα)
    (integrableOn_id_spectrallyPositiveStableTriplet_Ioi hα one_pos)
  have hpow : Tendsto (fun y : ℝ => tripletLogLaplace T y / y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hy : Tendsto (fun y : ℝ => y ^ (α - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      TauCeti.tendsto_rpow_nhdsGT_zero (by linarith [hα.1])
    refine hy.congr' ?_; filter_upwards [self_mem_nhdsWithin] with y hypos
    rw [tripletLogLaplace_spectrallyPositiveStableTriplet hα hypos.le, Real.rpow_sub hypos,
      Real.rpow_one]
  have heq := tendsto_nhds_unique hpow hrel; linarith
/-- For `T = spectrallyPositiveStableTriplet α hα` with `1 < α < 2` and `c > 0`,
`(T.mapAffine c⁻¹ 0).drift = -(∫ r in Ioi c, r ∂T.levyMeasure) / c`. -/
theorem mul_mapAffine_drift_spectrallyPositiveStableTriplet {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 <
  c) : c * ((spectrallyPositiveStableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).drift =
  -∫ r in Ioi c, r ∂(spectrallyPositiveStableTriplet α hα).levyMeasure := by
  have h := LevyTriplet.mapAffine_drift_of_ae_nonneg (T := spectrallyPositiveStableTriplet α hα)
    (a := c⁻¹) (d := 0) (ne_of_gt (inv_pos.mpr hc))
    (ae_nonneg_levyMeasure_spectrallyPositiveStableTriplet hα)
    (integrableOn_id_spectrallyPositiveStableTriplet_Ioi hα one_pos)
  have habs : |c⁻¹|⁻¹ = c := by rw [abs_of_pos (inv_pos.mpr hc), inv_inv]
  rw [h, habs, spectrallyPositiveStableTriplet_drift_eq hα]; field_simp [hc.ne']; ring
/-- For `y ≥ 0`, `expNegRemainder y` is integrable against the Lévy measure of the triplet. -/
theorem integrable_expNegRemainder_spectrallyPositiveStableTriplet {α : ℝ} (hα : α ∈ Ioo 1 2)
    {y : ℝ} (hy : 0 ≤ y) : Integrable (fun r : ℝ => Real.expNegRemainder y r)
      (spectrallyPositiveStableTriplet α hα).levyMeasure := LevyTriplet.integrable_expNegRemainder _
    (ae_nonneg_levyMeasure_spectrallyPositiveStableTriplet hα)
    (integrableOn_id_spectrallyPositiveStableTriplet_Ioi hα one_pos) hy
/-- For `T = spectrallyPositiveStableTriplet α hα` with `1 < α < 2` and `y ≥ 0`,
`∫ r, expNegRemainder y r ∂T.levyMeasure = y ^ α`. -/
theorem integral_expNegRemainder_spectrallyPositiveStableTriplet_eq {α : ℝ} (hα : α ∈ Ioo 1 2)
    {y : ℝ} (hy : 0 ≤ y) : (∫ r, Real.expNegRemainder y r ∂
      (spectrallyPositiveStableTriplet α hα).levyMeasure) = y ^ α := by
  have h := LevyTriplet.integral_expNegRemainder_eq (spectrallyPositiveStableTriplet α hα)
    (ae_nonneg_levyMeasure_spectrallyPositiveStableTriplet hα)
    (integrableOn_id_spectrallyPositiveStableTriplet_Ioi hα one_pos) hy
  rw [h, tripletLogLaplace_spectrallyPositiveStableTriplet hα hy,
    spectrallyPositiveStableTriplet_drift_eq hα, spectrallyPositiveStableTriplet_gaussVar hα,
    NNReal.coe_zero]
  ring
end TauCeti.Probability
