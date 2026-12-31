/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Analysis.SpecialFunctions.Exp.LaplaceKernel
public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Basic
public import TauCeti.Probability.Distributions.Stable.LevyMeasure.Triplet
public import TauCeti.Probability.Distributions.Stable.LevyMeasure.Basic
public import TauCeti.Probability.Distributions.Stable.SmallJump.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.InfinitelyDivisible.Convergence
public import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-!
# Triplet calculations for the spectrally positive stable law

The Lévy–Khintchine triplet of the spectrally positive stable law `S₀(α, 1, s_α, m_α)`, its
Lévy measure, Laplace exponent, truncated moments and affine scalings. The analysis also records
general facts about Laplace exponents and truncated second moments of arbitrary Lévy triplets.
-/
public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology BoundedContinuousFunction
namespace TauCeti.Probability
/-- The Lévy–Khintchine triplet of `S₀(α, 1, s_α, m_α)` for `1 < α < 2`. -/
noncomputable def stableTriplet (α : ℝ) (hα : α ∈ Ioo 1 2) : LevyTriplet :=
  (stableLevyTriplet α 1).mapAffine
    (ne_of_gt (NNReal.coe_pos.2 (stableScale_pos ⟨hα.1, hα.2.le⟩))) (stableLocation α)
/-- The defining equation of the stable Lévy–Khintchine triplet. -/
theorem stableTriplet_def {α : ℝ} (hα : α ∈ Ioo 1 2) : stableTriplet α hα =
  (stableLevyTriplet α 1).mapAffine (ne_of_gt (NNReal.coe_pos.2 (stableScale_pos ⟨hα.1, hα.2.le⟩)))
  (stableLocation α) := (rfl)
/-- The spectrally positive stable probability law `S₀(α, 1, s_α, m_α)` has Lévy–Khintchine
triplet `stableTriplet α hα`. -/
theorem hasLevyTriplet_stableTriplet {α : ℝ} (hα : α ∈ Ioo 1 2) : HasLevyTriplet (stableMeasure α 1
  (stableScale α) (stableLocation α)) (stableTriplet α hα) := by
  rw [stableTriplet_def hα]; exact hasLevyTriplet_stableMeasure ⟨by linarith [hα.1], hα.2⟩ (by simp)
    (stableScale_pos ⟨hα.1, hα.2.le⟩).ne' (stableLocation α)
/-- The Lévy measure of `stableTriplet α hα` is `s_α ^ α` times the standard stable Lévy
measure. -/
@[simp]
theorem stableTriplet_levyMeasure {α : ℝ} (hα : α ∈ Ioo 1 2) :
    (stableTriplet α hα).levyMeasure =
      ENNReal.ofReal ((stableScale α : ℝ) ^ α) • stableLevyMeasure α 1 := by
  rw [(hasLevyTriplet_stableTriplet hα).levyMeasure_of_stableMeasure]
/-- The Lévy measure of `stableTriplet α hα` is supported on `[0, ∞)`. -/
theorem ae_nonneg_levyMeasure_stableTriplet {α : ℝ} (hα : α ∈ Ioo 1 2) :
    ∀ᵐ r ∂(stableTriplet α hα).levyMeasure, 0 ≤ r := by
  have hα1 : α ∈ Ioc 1 2 := ⟨hα.1, hα.2.le⟩
  have hT := hasLevyTriplet_stableTriplet hα
  rw [hT.levyMeasure_of_stableMeasure]
  have hsupp : ∀ᵐ r ∂stableLevyMeasure α 1, 0 ≤ r := by
    filter_upwards [ae_mul_nonpos_stableLevyMeasure (α := α) (β := 1) (t := -1) (by simp) (by
      norm_num)] with r hr; linarith
  refine (Measure.ae_ennreal_smul_measure_iff ?_).2 hsupp
  have hpos : 0 < (stableScale α : ℝ) ^ α :=
    Real.rpow_pos_of_pos (coe_stableScale_pos hα1) α
  exact (ENNReal.ofReal_pos.mpr hpos).ne'
/-- The Gaussian variance of `stableTriplet α hα` vanishes. -/
@[simp]
theorem stableTriplet_gaussVar {α : ℝ} (hα : α ∈ Ioo 1 2) : (stableTriplet α hα).gaussVar = 0 := by
  rw [stableTriplet_def hα, LevyTriplet.mapAffine_gaussVar, stableLevyTriplet_gaussVar, mul_zero]
/-- The Laplace exponent of `stableTriplet α hα` is `y ^ α` for `y ≥ 0`. -/
theorem tripletLogLaplace_stableTriplet {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} (hy : 0 ≤ y) :
    tripletLogLaplace (stableTriplet α hα) y = y ^ α := by
  have hα1 : α ∈ Ioc 1 2 := ⟨hα.1, hα.2.le⟩
  have hT := hasLevyTriplet_stableTriplet hα
  rw [← hT.logLaplace_eq (ae_nonneg_levyMeasure_stableTriplet hα) hy, TauCeti.logLaplace_def]; exact
    cgf_id_stableMeasure_stableScale hα1 hy
/-- The identity is integrable against the Lévy measure of `stableTriplet α hα` on `(1, ∞)`. -/
theorem integrableOn_id_stableTriplet_Ioi_one {α : ℝ} (hα : α ∈ Ioo 1 2) : IntegrableOn (fun r : ℝ
  => r) (Ioi (1 : ℝ)) (stableTriplet α hα).levyMeasure := by
  have hα0 : α ∈ Ioo 0 2 := ⟨by linarith [hα.1], hα.2⟩
  have hT := hasLevyTriplet_stableTriplet hα
  have hpar : Integrable (fun x : ℝ => x) (paretoMeasure 1 α) :=
    (integrable_id_paretoMeasure_iff one_pos (by linarith [hα.1])).2 hα.1
  have hsmall : Integrable (fun x : ℝ => x) ((stableLevyMeasure α 1).restrict (Ioi (1 : ℝ))) := by
    rw [stableLevyMeasure_restrict_Ioi hα0 (by simp) one_pos]; exact hpar.smul_measure
      ENNReal.ofReal_ne_top
  have hscaled : Integrable (fun x : ℝ => x) (ENNReal.ofReal ((stableScale α : ℝ) ^ α) •
    (stableLevyMeasure α 1).restrict (Ioi (1 : ℝ))) :=
    hsmall.smul_measure ENNReal.ofReal_ne_top
  rw [IntegrableOn, hT.levyMeasure_of_stableMeasure, Measure.restrict_smul]; exact hscaled
private theorem abs_levyLaplaceIntegrand_div_le_of_nonneg {r y : ℝ} (hr : 0 ≤ r) (hy0 : 0 < y)
    (hy1 : y < 1) :
    |TauCeti.levyLaplaceIntegrand y r / y| ≤
      (Iic (1 : ℝ)).indicator (fun r => min 1 (r ^ 2)) r +
        (Ioi (1 : ℝ)).indicator (fun r => r) r := by
  by_cases hr1 : r ≤ 1
  · have htr : Real.truncate 1 r = r := by
      rw [Real.truncate_of_abs_le (by rwa [abs_of_nonneg hr])]
    rw [TauCeti.levyLaplaceIntegrand_def, htr, abs_div, abs_of_pos hy0]
    have hyabs : |y * r| ≤ 1 := by
      rw [abs_mul, abs_of_pos hy0, abs_of_nonneg hr]; nlinarith [hy1, hr, hy0]
    have hmain : |Real.exp ((-y) * r) - 1 + y * r| ≤ y ^ 2 * r ^ 2 := by
      simpa only [laplaceKernel_def] using abs_laplaceKernel_le (y := y) (r := r) hyabs
    have hdiv : |Real.exp ((-y) * r) - 1 + y * r| / y ≤ y * r ^ 2 := by
      rw [div_le_iff₀ hy0]
      have : y * r ^ 2 * y = y ^ 2 * r ^ 2 := by ring
      rw [this]; exact hmain
    have hyr : y * r ^ 2 ≤ min 1 (r ^ 2) := by
      rw [min_eq_right (by nlinarith [hr, hr1] : r ^ 2 ≤ 1)]; nlinarith [hy1, sq_nonneg r]
    simp only [Set.indicator_of_mem (show r ∈ Iic (1 : ℝ) from mem_Iic.mpr hr1),
      Set.indicator_of_notMem (show r ∉ Ioi (1 : ℝ) from not_lt.mpr hr1), add_zero]
    exact hdiv.trans hyr
  · have hrgt : 1 < r := lt_of_not_ge hr1
    have htr : Real.truncate 1 r = 0 := by
      rw [Real.truncate_of_lt_abs]; rw [abs_of_nonneg hr]; exact hrgt
    rw [TauCeti.levyLaplaceIntegrand_def, htr, mul_zero, add_zero, abs_div, abs_of_pos hy0]
    have hneg : (-y) * r ≤ 0 := by
      have hmul : 0 ≤ y * r := mul_nonneg hy0.le hr
      rw [neg_mul]; linarith
    have hpos : 0 ≤ 1 - Real.exp ((-y) * r) := by
      have := Real.exp_le_one_iff.2 hneg
      linarith
    have heq : Real.exp ((-y) * r) - 1 = -(1 - Real.exp ((-y) * r)) := by ring
    rw [heq, abs_neg, abs_of_nonneg hpos]
    have hineq : 1 - Real.exp ((-y) * r) ≤ y * r := by
      have h := Real.one_sub_le_exp_neg (y * r)
      have harg : -(y * r) = (-y) * r := by ring
      rw [harg] at h; linarith
    have hdiv : (1 - Real.exp ((-y) * r)) / y ≤ r := by
      rw [div_le_iff₀ hy0]; nlinarith [hineq]
    simp only [Set.indicator_of_notMem (show r ∉ Iic (1 : ℝ) from hr1),
      Set.indicator_of_mem (show r ∈ Ioi (1 : ℝ) from mem_Ioi.mpr hrgt), zero_add]
    exact hdiv
private theorem tendsto_levyLaplaceIntegrand_div_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun y : ℝ => TauCeti.levyLaplaceIntegrand y r / y) (𝓝[>] (0 : ℝ))
      (𝓝 (-((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r))) := by
  have hderiv : HasDerivAt (fun y : ℝ => Real.exp ((-y) * r)) (-r) 0 := by
    have hlin : HasDerivAt (fun y : ℝ => (-y) * r) (-r) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).neg.mul_const r
      simpa using h
    have h := hlin.exp
    simpa using h
  have hslope := hderiv.tendsto_slope_zero_right
  have hlim_quot : Tendsto (fun y : ℝ => (Real.exp ((-y) * r) - 1) / y) (𝓝[>] (0 : ℝ))
      (𝓝 (-r)) := by
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    simp [div_eq_inv_mul]
  have hf_eq : -((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r) = -r + Real.truncate 1 r := by
    by_cases hr1 : r ≤ 1
    · have htr : Real.truncate 1 r = r := by
        rw [Real.truncate_of_abs_le (by rwa [abs_of_nonneg hr])]
      have hnot : r ∉ Ioi (1 : ℝ) := not_lt.mpr hr1
      simp [hnot, htr]
    · have hrgt : 1 < r := lt_of_not_ge hr1
      have htr : Real.truncate 1 r = 0 := by
        rw [Real.truncate_of_lt_abs (by rwa [abs_of_nonneg hr])]
      have hmem : r ∈ Ioi (1 : ℝ) := mem_Ioi.mpr hrgt
      simp [hmem, htr]
  rw [hf_eq]
  have hsum := hlim_quot.add (tendsto_const_nhds (x := Real.truncate 1 r))
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hypos
  have hy0 : 0 < y := hypos
  rw [TauCeti.levyLaplaceIntegrand_def]
  field_simp [hy0.ne']
/-- If `T` has a Lévy measure supported on `[0, ∞)` and an integrable tail on `(1, ∞)`, then its
Laplace exponent divided by `y` tends to minus the drift minus the tail first moment. -/
theorem tendsto_tripletLogLaplace_div (T : LevyTriplet)
    (hν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r)
    (hint : IntegrableOn (fun r : ℝ => r) (Ioi (1 : ℝ)) T.levyMeasure) :
    Tendsto (fun y : ℝ => tripletLogLaplace T y / y) (𝓝[>] (0 : ℝ))
      (𝓝 (-(T.drift + ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure))) := by
  let g : ℝ → ℝ := fun r =>
    (Iic (1 : ℝ)).indicator (fun r => min 1 (r ^ 2)) r +
      (Ioi (1 : ℝ)).indicator (fun r => r) r
  have hint1 : Integrable (fun r : ℝ => (Iic (1 : ℝ)).indicator (fun r => min 1 (r ^ 2)) r)
    T.levyMeasure :=
    T.integrable_min_one_sq.indicator measurableSet_Iic
  have hint2 : Integrable (fun r : ℝ => (Ioi (1 : ℝ)).indicator (fun r => r) r) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2 hint
  have hintg : Integrable g T.levyMeasure := hint1.add hint2
  have hbound : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ r ∂T.levyMeasure,
      ‖TauCeti.levyLaplaceIntegrand y r / y‖ ≤ g r := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)] with y hypos hy1
    filter_upwards [hν] with r hr
    exact abs_levyLaplaceIntegrand_div_le_of_nonneg hr hypos hy1
  let f : ℝ → ℝ := -((Ioi (1 : ℝ)).indicator (fun r => r))
  have hlim : ∀ᵐ r ∂T.levyMeasure,
      Tendsto (fun y : ℝ => TauCeti.levyLaplaceIntegrand y r / y) (𝓝[>] (0 : ℝ))
        (𝓝 (f r)) := by
    filter_upwards [hν] with r hr
    exact tendsto_levyLaplaceIntegrand_div_of_nonneg hr
  have hlimInt : Tendsto (fun y : ℝ => ∫ r, TauCeti.levyLaplaceIntegrand y r / y ∂T.levyMeasure)
    (𝓝[>] (0 : ℝ)) (𝓝 (-∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure)) := by
    have hF_meas : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun r : ℝ =>
      TauCeti.levyLaplaceIntegrand y r / y) T.levyMeasure :=
      Eventually.of_forall fun y =>
        ((TauCeti.measurable_levyLaplaceIntegrand y).div_const y).aestronglyMeasurable
    have h := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (μ := T.levyMeasure) (F := fun y r => TauCeti.levyLaplaceIntegrand y r / y)
      (f := f) g hF_meas hbound hintg hlim
    have hval : (∫ r, f r ∂T.levyMeasure) = -∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure := by
      dsimp only [f]
      simp only [Pi.neg_apply]
      rw [integral_neg, integral_indicator measurableSet_Ioi]
    simpa only [hval] using h
  have hgauss : Tendsto (fun y : ℝ => (T.gaussVar : ℝ) * y / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun y : ℝ => y) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (h.const_mul (T.gaussVar : ℝ)).div_const 2
  have htriplet : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), tripletLogLaplace T y / y =
      -T.drift + (T.gaussVar : ℝ) * y / 2 +
        ∫ r, TauCeti.levyLaplaceIntegrand y r / y ∂T.levyMeasure := by
    filter_upwards [self_mem_nhdsWithin] with y hypos
    have hy0 : 0 < y := hypos
    rw [tripletLogLaplace_def, add_div, add_div]
    have h1 : (-T.drift * y) / y = -T.drift := by field_simp [hy0.ne']
    have h2 : ((T.gaussVar : ℝ) * y ^ 2 / 2) / y = (T.gaussVar : ℝ) * y / 2 := by
      field_simp [hy0.ne']
    rw [h1, h2, ← integral_div]
  have hrel0 : Tendsto (fun y : ℝ => -T.drift + (T.gaussVar : ℝ) * y / 2 +
      ∫ r, TauCeti.levyLaplaceIntegrand y r / y ∂T.levyMeasure) (𝓝[>] (0 : ℝ))
      (𝓝 (-(T.drift + ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure))) := by
    have h := (hlimInt.const_add (-T.drift)).add hgauss
    have hlim_eq : (-T.drift + -∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure) + 0 =
        -(T.drift + ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure) := by ring
    rw [hlim_eq] at h
    refine h.congr' ?_
    filter_upwards with y
    ring
  refine hrel0.congr' ?_
  exact htriplet.mono fun y hy => hy.symm
/-- The drift of `stableTriplet α hα` is minus the first moment of its Lévy measure over
`(1, ∞)`. -/
theorem stableTriplet_drift_eq {α : ℝ} (hα : α ∈ Ioo 1 2) : (stableTriplet α hα).drift = -∫ r in Ioi
  (1 : ℝ), r ∂(stableTriplet α hα).levyMeasure := by
  let T := stableTriplet α hα
  have hrel : Tendsto (fun y : ℝ => tripletLogLaplace T y / y) (𝓝[>] (0 : ℝ))
      (𝓝 (-(T.drift + ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure))) :=
    tendsto_tripletLogLaplace_div T (ae_nonneg_levyMeasure_stableTriplet hα)
      (integrableOn_id_stableTriplet_Ioi_one hα)
  have hpow : Tendsto (fun y : ℝ => tripletLogLaplace T y / y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hy : Tendsto (fun y : ℝ => y ^ (α - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      TauCeti.tendsto_rpow_nhdsGT_zero (by linarith [hα.1])
    refine hy.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hypos
    rw [tripletLogLaplace_stableTriplet hα hypos.le, Real.rpow_sub hypos, Real.rpow_one]
  have heq := tendsto_nhds_unique hpow hrel
  linarith
/-- The truncated second moment of the Lévy measure of any Lévy triplet vanishes as the
truncation shrinks. -/
theorem tendsto_integral_sq_Icc_zero (T : LevyTriplet) : Tendsto (fun c : ℝ =>
    ∫ r in Icc (-c) c, r ^ 2 ∂T.levyMeasure) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun c : ℝ => ∫ r, (Icc (-c) c).indicator (fun r : ℝ => r ^ 2) r ∂T.levyMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (μ := T.levyMeasure) (F := fun c r => (Icc (-c) c).indicator (fun r : ℝ => r ^ 2) r)
      (f := fun _ => (0 : ℝ)) (fun r => min 1 (r ^ 2)) ?_ ?_ T.integrable_min_one_sq ?_
    · simpa only [integral_zero] using hlim
    · refine Eventually.of_forall fun c => ?_
      exact ((measurable_id.pow_const 2).indicator measurableSet_Icc).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin,
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds zero_lt_one)]
        with c hc hc1
      have hc0 : 0 < c := hc
      have hc1' : c < 1 := hc1
      filter_upwards with r
      rw [Real.norm_eq_abs]
      by_cases hr : r ∈ Icc (-c) c
      · have hmem : r ∈ Icc (-1 : ℝ) 1 :=
          ⟨by linarith [hr.1, hc0, hc1'], by linarith [hr.2, hc1']⟩
        have hr2 : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one r).2 (abs_le.2 hmem)
        rw [indicator_of_mem hr, abs_of_nonneg (sq_nonneg r), min_eq_right hr2]
      · rw [indicator_of_notMem hr, abs_zero]
        exact le_min zero_le_one (sq_nonneg r)
    · filter_upwards with r
      by_cases hr : r = 0
      · subst hr
        have hzero : (fun c : ℝ => (Icc (-c) c).indicator (fun r : ℝ => r ^ 2) 0) =
            fun _ => 0 := by
          funext c; simp
        rw [hzero]
        exact tendsto_const_nhds
      · have hne : 0 < |r| := abs_pos.mpr hr
        have hev : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), c < |r| :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hne)
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
        filter_upwards [hev] with c hc
        have hnot : r ∉ Icc (-c) c := by
          intro hmem
          have : |r| ≤ c := abs_le.mpr ⟨hmem.1, hmem.2⟩
          linarith
        rw [indicator_of_notMem hnot]
  refine h.congr' ?_
  filter_upwards with c
  exact integral_indicator measurableSet_Icc
/-- The truncated second moment of the Lévy measure of `stableTriplet` vanishes as the truncation
  shrinks. -/
theorem tendsto_integral_sq_stableTriplet_Icc_zero {α : ℝ} (hα : α ∈ Ioo 1 2) :
    Tendsto (fun c : ℝ => ∫ r in Icc (-c) c, r ^ 2 ∂(stableTriplet α hα).levyMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_integral_sq_Icc_zero (stableTriplet α hα)
/-- For any Lévy triplet `T` and `c > 0`, the truncated variance of the affine image by
`x ↦ c⁻¹ x` is `(c⁻¹) ^ 2` times the Gaussian variance plus the second moment over `[-c, c]`. -/
theorem truncVar_mapAffine (T : LevyTriplet) {c : ℝ} (hc : 0 < c) :
    ((T.mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).truncVar) =
      c⁻¹ ^ 2 * (T.gaussVar + ∫ r in Icc (-c) c, r ^ 2 ∂T.levyMeasure) := by
  rw [LevyTriplet.truncVar_def, LevyTriplet.coe_mapAffine_gaussVar,
    LevyTriplet.mapAffine_levyMeasure]
  have hmeas : Measurable (fun x : ℝ => c⁻¹ * x) := measurable_const.mul measurable_id
  have hval : (∫ x in Icc (-1) 1, x ^ 2 ∂T.levyMeasure.map (c⁻¹ * ·)) =
      c⁻¹ ^ 2 * ∫ r in Icc (-c) c, r ^ 2 ∂T.levyMeasure := by
    rw [setIntegral_map measurableSet_Icc (by fun_prop) hmeas.aemeasurable]
    have hpre : (fun x : ℝ => c⁻¹ * x) ⁻¹' Icc (-1) 1 = Icc (-c) c := by
      simpa only [div_inv_eq_mul, mul_one, one_mul, neg_one_mul] using
        (Set.preimage_const_mul_Icc₀ (-1) (1 : ℝ) (inv_pos.mpr hc))
    rw [hpre]
    have hfun : (fun x : ℝ => (c⁻¹ * x) ^ 2) = fun x => c⁻¹ ^ 2 * x ^ 2 := by funext x; ring
    rw [hfun, integral_const_mul]
  rw [hval]
  ring
/-- The truncated second moment of the affine image of `stableTriplet α hα` by `x ↦ c⁻¹ x`
  equals `(c⁻¹) ^ 2` times the second moment of the Lévy measure of `stableTriplet α hα` over
  `[-c, c]`. -/
theorem truncVar_mapAffine_stableTriplet {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c) :
    ((stableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).truncVar =
      c⁻¹ ^ 2 * ∫ r in Icc (-c) c, r ^ 2 ∂(stableTriplet α hα).levyMeasure := by
  rw [truncVar_mapAffine _ hc, stableTriplet_gaussVar, NNReal.coe_zero, zero_add]
private theorem integrableOn_id_stableTriplet_Ioi_of_pos {α : ℝ} (hα : α ∈ Ioo 1 2) {c : ℝ}
    (hc : 0 < c) :
    IntegrableOn (fun r : ℝ => r) (Ioi c) (stableTriplet α hα).levyMeasure := by
  let T := stableTriplet α hα
  rcases le_or_gt 1 c with hc1 | hc1
  · exact (integrableOn_id_stableTriplet_Ioi_one hα).mono_set (Ioi_subset_Ioi hc1)
  · have h1ind : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r)) T.levyMeasure :=
      (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_id_stableTriplet_Ioi_one hα)
    have hid : IntegrableOn (fun r : ℝ => r) (Ioc c 1) T.levyMeasure := by
      have hmin : Integrable (fun r : ℝ => min 1 (r ^ 2)) (T.levyMeasure.restrict (Ioc c 1)) :=
        T.integrable_min_one_sq.integrableOn
      have hsq : Integrable (fun r : ℝ => r ^ 2) (T.levyMeasure.restrict (Ioc c 1)) := by
        refine hmin.congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hr0 : 0 ≤ r := (lt_trans hc hr.1).le
        have hr1 : r ≤ 1 := hr.2
        rw [min_eq_right (by nlinarith : r ^ 2 ≤ 1)]
      have hbound : Integrable (fun r : ℝ => r ^ 2 / c) (T.levyMeasure.restrict (Ioc c 1)) :=
        hsq.div_const c
      refine hbound.mono' (by fun_prop : AEStronglyMeasurable (fun r : ℝ => r)
        (T.levyMeasure.restrict (Ioc c 1))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hrpos : 0 < r := lt_trans hc hr.1
      rw [Real.norm_eq_abs, abs_of_pos hrpos, le_div_iff₀ hc]
      nlinarith [hr.1]
    have h2ind : Integrable ((Ioc c 1).indicator (fun r : ℝ => r)) T.levyMeasure :=
      (integrable_indicator_iff measurableSet_Ioc).2 hid
    have hunion : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) +
        (Ioc c 1).indicator (fun r : ℝ => r)) T.levyMeasure := h1ind.add h2ind
    have hindicator : Integrable ((Ioi c).indicator (fun r : ℝ => r)) T.levyMeasure := by
      refine hunion.congr ?_
      filter_upwards with r
      by_cases h1 : (1 : ℝ) < r
      · have hc_mem : c < r := lt_trans hc1 h1
        have hn2 : r ∉ Ioc c 1 := fun h => not_lt_of_ge h.2 h1
        simp [Set.indicator_of_mem (mem_Ioi.mpr h1),
          Set.indicator_of_mem (mem_Ioi.mpr hc_mem), Set.indicator_of_notMem hn2]
      · have hnot1 : r ∉ Ioi (1 : ℝ) := not_lt.mpr (le_of_not_gt h1)
        by_cases hc_r : c < r
        · have hle1 : r ≤ 1 := le_of_not_gt h1
          have hmem : r ∈ Ioc c 1 := ⟨hc_r, hle1⟩
          have hc_mem : r ∈ Ioi c := mem_Ioi.mpr hc_r
          simp [Set.indicator_of_notMem hnot1, Set.indicator_of_mem hmem,
            Set.indicator_of_mem hc_mem]
        · have hnotc : r ∉ Ioi c := not_lt.mpr (le_of_not_gt hc_r)
          have hn2 : r ∉ Ioc c 1 := fun h => hc_r h.1
          simp [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hn2,
            Set.indicator_of_notMem hnotc]
    exact (integrable_indicator_iff measurableSet_Ioi).1 hindicator
/-- For `c > 0`, `c` times the drift of `(stableTriplet α hα).mapAffine (c⁻¹) 0` equals minus the
first moment of its Lévy measure over `(c, ∞)`. -/
theorem mul_mapAffine_drift_stableTriplet {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c) :
    c * ((stableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).drift =
      -∫ r in Ioi c, r ∂(stableTriplet α hα).levyMeasure := by
  let T := stableTriplet α hα
  have hν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r := ae_nonneg_levyMeasure_stableTriplet hα
  have hd : T.drift = -∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure := stableTriplet_drift_eq hα
  have hI1 : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_id_stableTriplet_Ioi_one hα)
  have hIc : Integrable ((Ioi c).indicator (fun r : ℝ => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (integrableOn_id_stableTriplet_Ioi_of_pos hα hc)
  have hformula : c * (T.mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).drift =
      T.drift + ∫ x, x * ((Icc (-c) c).indicator (1 : ℝ → ℝ) x -
        (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x) ∂T.levyMeasure := by
    rw [LevyTriplet.mapAffine_drift]
    have habs : |c⁻¹|⁻¹ = c := by rw [abs_of_pos (inv_pos.mpr hc), inv_inv]
    simp only [habs]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, one_mul]
    ring
  have hae : ∀ᵐ x ∂T.levyMeasure,
      x * ((Icc (-c) c).indicator (1 : ℝ → ℝ) x - (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x) =
        (Ioi (1 : ℝ)).indicator (fun x : ℝ => x) x -
          (Ioi c).indicator (fun x : ℝ => x) x := by
    filter_upwards [hν] with x hx
    have hnegc : -c ≤ x := by linarith [hx]
    have hneg1 : (-1 : ℝ) ≤ x := by linarith [hx]
    by_cases hxc : x ≤ c <;> by_cases hx1 : x ≤ 1
    · have h1 : x ∈ Icc (-c) c := ⟨hnegc, hxc⟩
      have h2 : x ∈ Icc (-1 : ℝ) 1 := ⟨hneg1, hx1⟩
      have hn1 : x ∉ Ioi (1 : ℝ) := not_lt.mpr hx1
      have hnc : x ∉ Ioi c := not_lt.mpr hxc
      simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem hn1,
        Set.indicator_of_notMem hnc]
    · have hx1' : 1 < x := lt_of_not_ge hx1
      have h1 : x ∈ Icc (-c) c := ⟨hnegc, hxc⟩
      have h2 : x ∉ Icc (-1 : ℝ) 1 := fun h => hx1 h.2
      have hn1 : x ∈ Ioi (1 : ℝ) := mem_Ioi.mpr hx1'
      have hnc : x ∉ Ioi c := not_lt.mpr hxc
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem hn1,
        Set.indicator_of_notMem hnc]
    · have hxc' : c < x := lt_of_not_ge hxc
      have h1 : x ∉ Icc (-c) c := fun h => hxc h.2
      have h2 : x ∈ Icc (-1 : ℝ) 1 := ⟨hneg1, hx1⟩
      have hn1 : x ∉ Ioi (1 : ℝ) := not_lt.mpr hx1
      have hnc : x ∈ Ioi c := mem_Ioi.mpr hxc'
      simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_notMem hn1,
        Set.indicator_of_mem hnc]
    · have hx1' : 1 < x := lt_of_not_ge hx1
      have hxc' : c < x := lt_of_not_ge hxc
      have h1 : x ∉ Icc (-c) c := fun h => hxc h.2
      have h2 : x ∉ Icc (-1 : ℝ) 1 := fun h => hx1 h.2
      have hn1 : x ∈ Ioi (1 : ℝ) := mem_Ioi.mpr hx1'
      have hnc : x ∈ Ioi c := mem_Ioi.mpr hxc'
      simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem hn1,
        Set.indicator_of_mem hnc]
  have hint_eq : (∫ x, x * ((Icc (-c) c).indicator (1 : ℝ → ℝ) x -
      (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x) ∂T.levyMeasure) =
      ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure - ∫ r in Ioi c, r ∂T.levyMeasure := by
    rw [integral_congr_ae hae, integral_sub hI1 hIc]
    simp only [integral_indicator measurableSet_Ioi]
  rw [hformula, hd, hint_eq]
  ring
private theorem laplaceKernel_ae_eq_levyLaplaceIntegrand {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} :
    (fun r : ℝ => laplaceKernel y r) =ᵐ[(stableTriplet α hα).levyMeasure]
      fun r => TauCeti.levyLaplaceIntegrand y r +
        y * ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r) r) := by
  filter_upwards [ae_nonneg_levyMeasure_stableTriplet hα] with r hr
  by_cases hr1 : r ≤ 1
  · have htr : Real.truncate 1 r = r := by
      rw [Real.truncate_of_abs_le (by rwa [abs_of_nonneg hr])]
    have hnot : r ∉ Ioi (1 : ℝ) := not_lt.mpr hr1
    simp only [laplaceKernel_def, TauCeti.levyLaplaceIntegrand_def, htr,
      indicator_of_notMem hnot, mul_zero, add_zero]
  · have hrgt : 1 < r := lt_of_not_ge hr1
    have htr : Real.truncate 1 r = 0 := by
      rw [Real.truncate_of_lt_abs (by rwa [abs_of_nonneg hr])]
    simp only [laplaceKernel_def, TauCeti.levyLaplaceIntegrand_def, htr, mul_zero, add_zero,
      indicator_of_mem (mem_Ioi.mpr hrgt)]
/-- The Laplace kernel is integrable against the stable Lévy measure for `0 ≤ y`. -/
theorem integrable_laplaceKernel_stableTriplet {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} (hy : 0 ≤ y) :
    Integrable (fun r : ℝ => laplaceKernel y r) (stableTriplet α hα).levyMeasure := by
  let T := stableTriplet α hα
  have hLK : Integrable (TauCeti.levyLaplaceIntegrand y) T.levyMeasure :=
    T.integrable_levyLaplaceIntegrand (ae_nonneg_levyMeasure_stableTriplet hα) hy
  have hI : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_id_stableTriplet_Ioi_one hα)
  exact (hLK.add (hI.const_mul y)).congr
    (laplaceKernel_ae_eq_levyLaplaceIntegrand (y := y) hα).symm
/-- The integral of the Laplace kernel against the stable Lévy measure is `y ^ α`. -/
theorem integral_laplaceKernel_stableTriplet_eq {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} (hy : 0 ≤ y) :
    (∫ r, laplaceKernel y r ∂(stableTriplet α hα).levyMeasure) = y ^ α := by
  let T := stableTriplet α hα
  have hdrift : T.drift = -∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure := stableTriplet_drift_eq hα
  have hLK : Integrable (TauCeti.levyLaplaceIntegrand y) T.levyMeasure :=
    T.integrable_levyLaplaceIntegrand (ae_nonneg_levyMeasure_stableTriplet hα) hy
  have hI : Integrable ((Ioi (1 : ℝ)).indicator (fun r : ℝ => r)) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2 (integrableOn_id_stableTriplet_Ioi_one hα)
  have hae := laplaceKernel_ae_eq_levyLaplaceIntegrand (y := y) hα
  rw [integral_congr_ae hae, integral_add hLK (hI.const_mul y), integral_const_mul,
    integral_indicator measurableSet_Ioi]
  have htl := tripletLogLaplace_stableTriplet hα hy
  have hlog : TauCeti.tripletLogLaplace T y = -T.drift * y + ∫ r, TauCeti.levyLaplaceIntegrand y r
    ∂T.levyMeasure := by
    rw [TauCeti.tripletLogLaplace_def, stableTriplet_gaussVar, NNReal.coe_zero, zero_mul, zero_div,
      add_zero]
  rw [hlog] at htl
  have hdr : T.drift = -∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure := hdrift
  rw [hdr] at htl; linarith
end TauCeti.Probability
