/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.Probability.GaltonWatson.Forest
public import TauCeti.Probability.GaltonWatson.Survival.Basic
public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.MeasureTheory.Function.TendstoInDistribution
public import TauCeti.Probability.Distributions.Stable.Classification
public import TauCeti.Analysis.Asymptotics.RegularVariation.Karamata
public import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
public import TauCeti.MeasureTheory.Integral.TruncatedMoment
public import TauCeti.MeasureTheory.Integral.DominatedConvergence
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Tails
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.TruncatedMoments
public import TauCeti.Probability.InfinitelyDivisible.LogLaplace.Basic
public import TauCeti.Probability.InfinitelyDivisible.ScaledRoot
public import TauCeti.Probability.Distributions.Stable.LevyMeasure.Triplet
public import TauCeti.Probability.Distributions.Pareto.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-!
# Triplet calculations for the stable Laplace asymptotics
Internal helper results describing the Lévy triplet of the spectrally positive stable law
`S₀(α, 1, s_α, m_α)` and the behavior of its truncated moments and affine scalings.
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
private theorem stableTriplet_eq {α : ℝ} (hα : α ∈ Ioo 1 2) : stableTriplet α hα =
  (stableLevyTriplet α 1).mapAffine (ne_of_gt (NNReal.coe_pos.2 (stableScale_pos ⟨hα.1, hα.2.le⟩)))
  (stableLocation α) := rfl
/-- The triplet `stableTriplet α hα` has the stable law `S₀(α, 1, s_α, m_α)` as its Lévy measure. -/
theorem hasLevyTriplet_stableTriplet {α : ℝ} (hα : α ∈ Ioo 1 2) : HasLevyTriplet (stableMeasure α 1
  (stableScale α) (stableLocation α)) (stableTriplet α hα) := by
  rw [stableTriplet_eq hα]; exact hasLevyTriplet_stableMeasure ⟨by linarith [hα.1], hα.2⟩ (by simp)
    (stableScale_pos ⟨hα.1, hα.2.le⟩).ne' (stableLocation α)
/-- The Lévy measure of `stableTriplet α hα` is supported on `[0, ∞)`. -/
theorem stableTriplet_ae_nonneg {α : ℝ} (hα : α ∈ Ioo 1 2) : ∀ᵐ r ∂(stableTriplet α hα).levyMeasure,
  0 ≤ r := by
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
theorem stableTriplet_gaussVar {α : ℝ} (hα : α ∈ Ioo 1 2) : (stableTriplet α hα).gaussVar = 0 := by
  rw [stableTriplet_eq hα, LevyTriplet.mapAffine_gaussVar, stableLevyTriplet_gaussVar, mul_zero]
/-- The Laplace exponent of `stableTriplet α hα` is `l ^ α` for `l ≥ 0`. -/
theorem stableTriplet_logLaplace {α : ℝ} (hα : α ∈ Ioo 1 2) {y : ℝ} (hy : 0 < y) : tripletLogLaplace
  (stableTriplet α hα) y = y ^ α := by
  have hα1 : α ∈ Ioc 1 2 := ⟨hα.1, hα.2.le⟩
  have hT := hasLevyTriplet_stableTriplet hα
  rw [← hT.logLaplace_eq (stableTriplet_ae_nonneg hα) hy.le, TauCeti.logLaplace_def]; exact
    cgf_id_stableMeasure_stableScale hα1 hy.le
/-- The identity is integrable against the Lévy measure of `stableTriplet α hα` on `(1, ∞)`. -/
theorem stableTriplet_integrableOn_id_Ioi_one {α : ℝ} (hα : α ∈ Ioo 1 2) : IntegrableOn (fun r : ℝ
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
/-- The drift of `stableTriplet α hα` is minus the truncated first moment of its Lévy measure. -/
theorem stableTriplet_drift_eq {α : ℝ} (hα : α ∈ Ioo 1 2) : (stableTriplet α hα).drift = -∫ r in Ioi
  (1 : ℝ), r ∂(stableTriplet α hα).levyMeasure := by
  let T := stableTriplet α hα
  have hTν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r := stableTriplet_ae_nonneg hα
  have hgt : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun y : ℝ => tripletLogLaplace T y / y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hy : Tendsto (fun y : ℝ => y ^ (α - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      TauCeti.tendsto_rpow_nhdsGT_zero (by linarith [hα.1])
    refine hy.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hypos; rw [stableTriplet_logLaplace hα hypos,
      Real.rpow_sub hypos, Real.rpow_one]
  let g : ℝ → ℝ := fun r =>
    (Iic (1 : ℝ)).indicator (fun r => min 1 (r ^ 2)) r +
      (Ioi (1 : ℝ)).indicator (fun r => r) r
  have hint1 : Integrable (fun r : ℝ => (Iic (1 : ℝ)).indicator (fun r => min 1 (r ^ 2)) r)
    T.levyMeasure := by
    have hmeas : AEStronglyMeasurable (fun r : ℝ => (Iic (1 : ℝ)).indicator (fun r => min 1 (r ^ 2))
      r) T.levyMeasure :=
      ((show Measurable fun r : ℝ => min 1 (r ^ 2) by fun_prop).indicator
        measurableSet_Iic).aestronglyMeasurable
    refine T.integrable_min_one_sq.mono' hmeas (ae_of_all _ fun r => ?_)
    by_cases hr : r ≤ 1
    · rw [indicator_of_mem (mem_Iic.mpr hr), Real.norm_eq_abs, abs_of_nonneg (le_min one_pos.le
      (sq_nonneg r))]
    · rw [indicator_of_notMem (show r ∉ Iic (1 : ℝ) from hr), norm_zero]
      exact le_min one_pos.le (sq_nonneg r)
  have hint2 : Integrable (fun r : ℝ => (Ioi (1 : ℝ)).indicator (fun r => r) r) T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (stableTriplet_integrableOn_id_Ioi_one hα)
  have hintg : Integrable g T.levyMeasure := hint1.add hint2
  have hbound : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), ∀ᵐ r ∂T.levyMeasure, ‖TauCeti.levyLaplaceIntegrand y r /
    y‖ ≤ g r := by
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)] with y hypos hy1; filter_upwards [hTν] with r hr; have hy0 :
      0 < y := hypos
    by_cases hr1 : r ≤ 1
    · have htr : Real.truncate 1 r = r := by
        rw [Real.truncate_of_abs_le (by rwa [abs_of_nonneg hr])]
      rw [TauCeti.levyLaplaceIntegrand_def, htr, Real.norm_eq_abs, abs_div, abs_of_pos hy0]
      have hyabs : |(-y) * r| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_pos hy0, abs_of_nonneg hr]; nlinarith [hy1, hr, hy0]
      have h := Real.abs_exp_sub_one_sub_id_le (x := (-y) * r) hyabs
      have hmain : |Real.exp ((-y) * r) - 1 + y * r| ≤ y ^ 2 * r ^ 2 := by
        have heq : Real.exp ((-y) * r) - 1 + y * r = Real.exp ((-y) * r) - 1 - ((-y) * r) := by ring
        rw [heq]; simpa only [mul_pow, neg_sq] using h
      have hdiv : |Real.exp ((-y) * r) - 1 + y * r| / y ≤ y * r ^ 2 := by
        rw [div_le_iff₀ hy0]; nlinarith [hmain, hy0]
      have hyr : y * r ^ 2 ≤ min 1 (r ^ 2) := by
        rw [min_eq_right (by nlinarith [hr, hr1] : r ^ 2 ≤ 1)]; nlinarith [hy1, sq_nonneg r]
      simp only [g, indicator_of_mem (mem_Iic.mpr hr1), indicator_of_notMem (show r ∉ Ioi (1 : ℝ)
        from not_lt.mpr hr1), add_zero]; exact hdiv.trans hyr
    · have hrgt : 1 < r := lt_of_not_ge hr1
      have htr : Real.truncate 1 r = 0 := by
        rw [Real.truncate_of_lt_abs]; rw [abs_of_nonneg hr]; exact hrgt
      rw [TauCeti.levyLaplaceIntegrand_def, htr, mul_zero, add_zero, Real.norm_eq_abs, abs_div,
        abs_of_pos hy0]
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
      have hdiv : (1 - Real.exp ((-y) * r)) / y ≤ r := by rw [div_le_iff₀ hy0]; nlinarith [hineq]
      simp only [g, indicator_of_notMem (show r ∉ Iic (1 : ℝ) from hr1), indicator_of_mem
        (mem_Ioi.mpr hrgt), zero_add]; exact hdiv
  let f : ℝ → ℝ := -((Ioi (1 : ℝ)).indicator (fun r => r))
  have hlim : ∀ᵐ r ∂T.levyMeasure, Tendsto (fun y : ℝ => TauCeti.levyLaplaceIntegrand y r / y) (𝓝[>]
    (0 : ℝ)) (𝓝 (f r)) := by
    filter_upwards [hTν] with r hr
    by_cases hr1 : r ≤ 1
    · have hf : f r = 0 := by
        simp only [f, Pi.neg_apply, indicator_of_notMem (show r ∉ Ioi (1 : ℝ) from not_lt.mpr
          hr1)]; simp
      rw [hf]
      have hup : Tendsto (fun y : ℝ => y * r ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hgt.mul_const (r ^ 2)
      refine squeeze_zero_norm' ?_ hup
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (eventually_lt_nhds zero_lt_one)] with y hypos hy1; have hy0 : 0 < y := hypos
      have htr : Real.truncate 1 r = r := by
        rw [Real.truncate_of_abs_le (by rwa [abs_of_nonneg hr])]
      rw [TauCeti.levyLaplaceIntegrand_def, htr, Real.norm_eq_abs, abs_div, abs_of_pos hy0]
      have hyabs : |(-y) * r| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_pos hy0, abs_of_nonneg hr]; nlinarith [hy1, hr, hy0]
      have h := Real.abs_exp_sub_one_sub_id_le (x := (-y) * r) hyabs
      have hmain : |Real.exp ((-y) * r) - 1 + y * r| ≤ y ^ 2 * r ^ 2 := by
        have heq : Real.exp ((-y) * r) - 1 + y * r = Real.exp ((-y) * r) - 1 - ((-y) * r) := by ring
        rw [heq]; simpa only [mul_pow, neg_sq] using h
      rw [div_le_iff₀ hy0]; nlinarith [hmain, hy0]
    · have hrgt : 1 < r := lt_of_not_ge hr1
      have hf : f r = -r := by simp only [f, Pi.neg_apply, indicator_of_mem (mem_Ioi.mpr hrgt)]
      rw [hf]
      have htr : Real.truncate 1 r = 0 := by
        rw [Real.truncate_of_lt_abs]; rw [abs_of_nonneg hr]; exact hrgt
      have hderiv : HasDerivAt (fun y : ℝ => Real.exp ((-y) * r)) (-r) 0 := by
        have hlin : HasDerivAt (fun y : ℝ => (-y) * r) (-r) 0 := by
          have h := (hasDerivAt_id (0 : ℝ)).neg.mul_const r
          simpa using h
        have h := hlin.exp
        simpa using h
      have hslope := hderiv.tendsto_slope_zero_right
      refine hslope.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hypos; have hy0 : 0 < y := hypos; simp
        [TauCeti.levyLaplaceIntegrand_def, htr]; field_simp [hy0.ne']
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
      change (∫ r, -((Ioi (1 : ℝ)).indicator (fun r => r) r) ∂T.levyMeasure) = _; rw [integral_neg,
        integral_indicator measurableSet_Ioi]
    simpa only [hval] using h
  have htriplet : ∀ᶠ y : ℝ in 𝓝[>] (0 : ℝ), tripletLogLaplace T y / y = -T.drift + ∫ r,
    TauCeti.levyLaplaceIntegrand y r / y ∂T.levyMeasure := by
    filter_upwards [self_mem_nhdsWithin] with y hypos; have hy0 : 0 < y := hypos; rw
      [tripletLogLaplace_def, stableTriplet_gaussVar, NNReal.coe_zero, zero_mul, zero_div]
    have hintdiv : (∫ r, TauCeti.levyLaplaceIntegrand y r ∂T.levyMeasure) / y = ∫ r,
      TauCeti.levyLaplaceIntegrand y r / y ∂T.levyMeasure := by
      rw [integral_div]
    calc
      (-T.drift * y + 0 + ∫ r, TauCeti.levyLaplaceIntegrand y r ∂T.levyMeasure) / y
          = -T.drift + (∫ r, TauCeti.levyLaplaceIntegrand y r ∂T.levyMeasure) / y := by
              field_simp [hy0.ne']; ring
      _ = -T.drift + ∫ r, TauCeti.levyLaplaceIntegrand y r / y ∂T.levyMeasure := by rw [hintdiv]
  have hrel : Tendsto (fun y : ℝ => tripletLogLaplace T y / y) (𝓝[>] (0 : ℝ)) (𝓝 (-T.drift + -∫ r in
    Ioi (1 : ℝ), r ∂T.levyMeasure)) := by
    have hsum := hlimInt.const_add (-T.drift)
    exact hsum.congr' (htriplet.mono fun y hy => hy.symm)
  have heq := tendsto_nhds_unique hpow hrel
  linarith
/-- The truncated second moment of the Lévy measure of `stableTriplet` vanishes as the truncation
  shrinks. -/
theorem stableTriplet_tendsto_integral_sq_Icc_zero {α : ℝ} (hα : α ∈ Ioo 1 2) : Tendsto (fun c : ℝ
  => ∫ r in Icc (-c) c, r ^ 2 ∂(stableTriplet α hα).levyMeasure) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let T := stableTriplet α hα
  have h := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (μ := T.levyMeasure)
    (F := fun c r => (Icc (-c) c).indicator (fun r : ℝ => r ^ 2) r)
    (f := fun _ : ℝ => (0 : ℝ)) (bound := fun r : ℝ => min 1 (r ^ 2))
    (Eventually.of_forall fun c => ((by fun_prop : Measurable fun r : ℝ => r ^ 2).indicator
      measurableSet_Icc).aestronglyMeasurable)
    ?_ T.integrable_min_one_sq ?_
  · simp only [integral_zero] at h
    refine h.congr' ?_
    filter_upwards with c; rw [← integral_indicator measurableSet_Icc]
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with c hc
    refine ae_of_all _ fun r => ?_
    rw [Real.norm_eq_abs]
    by_cases hr : r ∈ Icc (-c) c
    · rw [indicator_of_mem hr]
      have hr2 : r ^ 2 ≤ 1 := by
        have h1 : |r| ≤ c := abs_le.mpr hr
        nlinarith [sq_abs r, hc.1, hc.2, abs_nonneg r]
      have hr0 : 0 ≤ r ^ 2 := sq_nonneg r
      rw [abs_of_nonneg hr0, min_eq_right hr2]
    · rw [indicator_of_notMem hr, abs_zero]
      exact le_min one_pos.le (sq_nonneg r)
  · filter_upwards with r
    by_cases hr : r = 0
    · subst r
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with c hc; have hc0 : 0 < c := mem_Ioi.mp hc
      have h0 : (0 : ℝ) ∈ Icc (-c) c := ⟨by linarith, by linarith⟩
      rw [indicator_of_mem h0]; norm_num
    · have hpos : 0 < |r| := abs_pos.mpr hr
      have hev : ∀ᶠ c : ℝ in 𝓝[>] (0 : ℝ), c < |r| :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds hpos)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with c hc
      have hnot : r ∉ Icc (-c) c := by intro h; have hrc : |r| ≤ c := abs_le.mpr h; linarith
      rw [indicator_of_notMem hnot]
/-- The tail first moment of the Lévy measure of `stableTriplet` vanishes at infinity. -/
theorem stableTriplet_tendsto_integral_Ioi_id_atTop {α : ℝ} (hα : α ∈ Ioo 1 2) : Tendsto (fun M : ℝ
  => ∫ r in Ioi M, r ∂(stableTriplet α hα).levyMeasure) atTop (𝓝 0) := by
  let T := stableTriplet α hα
  let g : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun r => r)
  have hg : Integrable g T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (stableTriplet_integrableOn_id_Ioi_one hα)
  have hsingle : ∀ r : ℝ, T.levyMeasure {r} = 0 := fun r =>
    (hasLevyTriplet_stableTriplet hα).levyMeasure_singleton_of_stableMeasure r
  have h := TauCeti.tendsto_setIntegral_setOf_le (μ := T.levyMeasure) hg measurable_id
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
  have haeM : ∀ᵐ r ∂T.levyMeasure, r ≠ M := by
    simpa using (measure_eq_zero_iff_ae_notMem (μ := T.levyMeasure)).mp (hsingle M)
  have hset : ({r : ℝ | M ≤ r} : Set ℝ) =ᵐ[T.levyMeasure] Ioi M := by
    filter_upwards [haeM] with r hr; simp only [mem_Ioi]; constructor
    · intro h; exact lt_of_le_of_ne h (Ne.symm hr)
    · intro h; exact le_of_lt h
  have hfun : ∀ᵐ r ∂T.levyMeasure, r ∈ Ioi M → g r = r := by
    filter_upwards with r hr; have hr1 : 1 < r := hM.trans_lt hr; simp only [g, indicator_of_mem
      (mem_Ioi.mpr hr1)]
  symm
  calc
    (∫ r in Ioi M, r ∂T.levyMeasure) = ∫ r in Ioi M, g r ∂T.levyMeasure := by
      exact (setIntegral_congr_ae measurableSet_Ioi hfun).symm
    _ = ∫ r in {r : ℝ | M ≤ r}, g r ∂T.levyMeasure := by exact (setIntegral_congr_set hset).symm
private noncomputable def invOrOne (c : ℝ) : ℝ := if c = 0 then 1 else c⁻¹
private theorem invOrOne_ne_zero (c : ℝ) : invOrOne c ≠ 0 := by
  unfold invOrOne; split_ifs with hc
  · norm_num
  · exact inv_ne_zero hc
/-- The affine image of the stable triplet by `x ↦ c⁻¹ x`. -/
noncomputable def scaledStableTriplet (α : ℝ) (hα : α ∈ Ioo 1 2) (c : ℝ) : LevyTriplet :=
  (stableTriplet α hα).mapAffine (invOrOne_ne_zero c) 0
/-- The affine image of `stableTriplet α hα` by `x ↦ c⁻¹ x`. -/
theorem scaledStableTriplet_eq {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c) : scaledStableTriplet α hα
  c = (stableTriplet α hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0 := by
  unfold scaledStableTriplet invOrOne; simp [hc.ne']
/-- The drift of the scaled stable triplet tends to `0` as the scaling constant tends to
  infinity. -/
theorem stableTriplet_tendsto_scale_drift_zero {α : ℝ} (hα : α ∈ Ioo 1 2) : Tendsto (fun c : ℝ => c
  * (scaledStableTriplet α hα c).drift) atTop (𝓝 0) := by
  let T := stableTriplet α hα
  have hTν : ∀ᵐ r ∂T.levyMeasure, 0 ≤ r := stableTriplet_ae_nonneg hα
  let g : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun r => r)
  have hg : Integrable g T.levyMeasure :=
    (integrable_indicator_iff measurableSet_Ioi).2
      (stableTriplet_integrableOn_id_Ioi_one hα)
  have hint_tendsto : Tendsto (fun c : ℝ => ∫ r, r * ((Icc (-c) c).indicator (1 : ℝ → ℝ) r - (Icc
    (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) r) ∂T.levyMeasure) atTop (𝓝 (∫ r in Ioi (1 : ℝ), r
    ∂T.levyMeasure)) := by
    have hbound : ∀ᶠ c : ℝ in atTop, ∀ᵐ r ∂T.levyMeasure, ‖r * ((Icc (-c) c).indicator (1 : ℝ → ℝ) r
      - (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) r)‖ ≤ g r := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with c hc1; filter_upwards [hTν] with r hr
      have hdiff : (Icc (-c) c).indicator (1 : ℝ → ℝ) r - (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) r =
        if r ≤ 1 then 0 else if r ≤ c then 1 else 0 := by
        by_cases hr1 : r ≤ 1
        · have hc_mem : r ∈ Icc (-c) c := ⟨by linarith [hr, hr1, hc1], hr1.trans hc1⟩
          have h1_mem : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr, hr1], hr1⟩
          simp [hr1, hc_mem, h1_mem]
        · have hrgt : 1 < r := lt_of_not_ge hr1
          have h1_not : r ∉ Icc (-1 : ℝ) 1 := fun h => by linarith [h.2, hrgt]
          by_cases hrc : r ≤ c
          · have hc_mem : r ∈ Icc (-c) c := ⟨by linarith [hr, hrc], hrc⟩
            simp [hr1, hrc, hc_mem, h1_not]
          · have hc_not : r ∉ Icc (-c) c := fun h => by linarith [h.2, hrc, hrgt]
            simp [hr1, hrc, h1_not, hc_not]
      rw [hdiff]
      by_cases hr1 : r ≤ 1
      · have hrhs : (if r ≤ 1 then (0 : ℝ) else if r ≤ c then 1 else 0) = 0 := by simp [hr1]
        rw [hrhs, mul_zero, norm_zero]
        have hg0 : 0 ≤ g r := by
          by_cases hin : r ∈ Ioi (1 : ℝ)
          · have : g r = r := by simp [g, indicator_of_mem hin]
            rw [this]; linarith [hin]
          · have : g r = 0 := by simp [g, indicator_of_notMem hin]
            rw [this]
        exact hg0
      · have hrgt : 1 < r := lt_of_not_ge hr1
        have hgr : g r = r := by simp only [g, indicator_of_mem (mem_Ioi.mpr hrgt)]
        rw [hgr]
        by_cases hrc : r ≤ c
        · have hval : (if r ≤ 1 then (0 : ℝ) else if r ≤ c then 1 else 0) = 1 := by
            simp [hr1, hrc]
          rw [hval, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
        · have hval : (if r ≤ 1 then (0 : ℝ) else if r ≤ c then 1 else 0) = 0 := by
            simp [hr1, hrc]
          rw [hval, mul_zero, norm_zero]; linarith
    have hlim : ∀ᵐ r ∂T.levyMeasure, Tendsto (fun c : ℝ => r * ((Icc (-c) c).indicator (1 : ℝ → ℝ) r
      - (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) r)) atTop (𝓝 (g r)) := by
      filter_upwards [hTν] with r hr
      by_cases hr1 : r ≤ 1
      · have hg0 : g r = 0 := by
          simp only [g, indicator_of_notMem (show r ∉ Ioi (1 : ℝ) from not_lt.mpr hr1)]
        rw [hg0]; refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℝ)]
          with c hc1; have hc_mem : r ∈ Icc (-c) c := ⟨by linarith [hr, hr1, hc1], hr1.trans
          hc1⟩; have h1_mem : r ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr, hr1], hr1⟩; simp [hc_mem,
          h1_mem]
      · have hrgt : 1 < r := lt_of_not_ge hr1
        have hgr : g r = r := by simp only [g, indicator_of_mem (mem_Ioi.mpr hrgt)]
        rw [hgr]; refine tendsto_const_nhds.congr' ?_; filter_upwards [eventually_ge_atTop r] with c
          hc; have hc_mem : r ∈ Icc (-c) c := ⟨by linarith [hr, hc], hc⟩
        have h1_not : r ∉ Icc (-1 : ℝ) 1 := fun h => by linarith [h.2, hrgt]
        simp [hc_mem, h1_not]
    have hF_meas : ∀ᶠ c : ℝ in atTop, AEStronglyMeasurable (fun r : ℝ => r * ((Icc (-c) c).indicator
      (1 : ℝ → ℝ) r - (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) r)) T.levyMeasure :=
      Eventually.of_forall fun c =>
        (measurable_id.mul ((measurable_const.indicator measurableSet_Icc).sub
          (measurable_const.indicator measurableSet_Icc))).aestronglyMeasurable
    have h := tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (μ := T.levyMeasure)
      (F := fun c r => r * ((Icc (-c) c).indicator (1 : ℝ → ℝ) r - (Icc (-1 : ℝ) 1).indicator (1 : ℝ
        → ℝ) r))
      (f := g) g hF_meas hbound hg hlim
    simpa only [g, integral_indicator measurableSet_Ioi] using h
  have hformula : ∀ᶠ c : ℝ in atTop, c * (scaledStableTriplet α hα c).drift = T.drift + ∫ r, r *
    ((Icc (-c) c).indicator (1 : ℝ → ℝ) r - (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) r) ∂T.levyMeasure
    := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc; rw [scaledStableTriplet_eq hα hc,
      LevyTriplet.mapAffine_drift]
    have habs : |c⁻¹|⁻¹ = c := by rw [abs_of_pos (inv_pos.mpr hc), inv_inv]
    rw [habs]
    have hIeq : c * (c⁻¹ * (stableTriplet α hα).drift + 0 + c⁻¹ * ∫ x, x * ((Icc (-c) c).indicator
      (1 : ℝ → ℝ) x - (Icc (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) x) ∂(stableTriplet α hα).levyMeasure) =
      (stableTriplet α hα).drift + ∫ x, x * ((Icc (-c) c).indicator (1 : ℝ → ℝ) x - (Icc (-1 : ℝ)
      1).indicator (1 : ℝ → ℝ) x) ∂(stableTriplet α hα).levyMeasure := by
      rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul,
        one_mul]; ring
    rw [hIeq]
  have hsum : Tendsto (fun c : ℝ => T.drift + ∫ r, r * ((Icc (-c) c).indicator (1 : ℝ → ℝ) r - (Icc
    (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) r) ∂T.levyMeasure) atTop (𝓝 (T.drift + ∫ r in Ioi (1 : ℝ), r
    ∂T.levyMeasure)) :=
    tendsto_const_nhds.add hint_tendsto
  have hzero : T.drift + ∫ r in Ioi (1 : ℝ), r ∂T.levyMeasure = 0 := by
    have hd := stableTriplet_drift_eq hα
    rw [hd]; ring
  have hsum0 : Tendsto (fun c : ℝ => T.drift + ∫ r, r * ((Icc (-c) c).indicator (1 : ℝ → ℝ) r - (Icc
    (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) r) ∂T.levyMeasure) atTop (𝓝 0) := by
    simpa only [hzero] using hsum
  exact hsum0.congr' (hformula.mono fun c hc => hc.symm)
/-- The truncated second moment of the scaled stable triplet equals `c ^ 2` times that of the
  original triplet on `[-c, c]`. -/
theorem stableTriplet_scale_truncVar_eq {α c : ℝ} (hα : α ∈ Ioo 1 2) (hc : 0 < c) : ((stableTriplet
  α hα).mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).truncVar = c⁻¹ ^ 2 * ∫ r in Icc (-c) c, r ^ 2
  ∂(stableTriplet α hα).levyMeasure := by
  rw [LevyTriplet.truncVar_def, LevyTriplet.coe_mapAffine_gaussVar, stableTriplet_gaussVar,
    NNReal.coe_zero, mul_zero, zero_add, LevyTriplet.mapAffine_levyMeasure]; have hmeas : Measurable
    (fun x : ℝ => c⁻¹ * x) := measurable_const.mul measurable_id; rw [setIntegral_map
    measurableSet_Icc (by fun_prop) hmeas.aemeasurable]
  have hpre : (fun x : ℝ => c⁻¹ * x) ⁻¹' Icc (-1) 1 = Icc (-c) c := by
    ext x
    have hle : c⁻¹ * x ≤ 1 ↔ x ≤ c := by rw [inv_mul_le_iff₀ hc, mul_one]
    have hge : -1 ≤ c⁻¹ * x ↔ -c ≤ x := by rw [le_inv_mul_iff₀ hc]; norm_num
    simp only [mem_preimage, mem_Icc, hle, hge]
  rw [hpre]
  have hfun : (fun x : ℝ => (c⁻¹ * x) ^ 2) = fun x => c⁻¹ ^ 2 * x ^ 2 := by funext x; ring
  rw [hfun, integral_const_mul]
end TauCeti.Probability
