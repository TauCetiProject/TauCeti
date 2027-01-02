/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Measure.NNReal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Integral.Bochner.Cumulative
import TauCeti.MeasureTheory.Integral.Bochner.Holder
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums
import TauCeti.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Lebesgue time measure on a finite nonnegative horizon

`TauCeti.Probability.timeMeasure T` is Lebesgue measure on `(0,T]` in nonnegative real
time, obtained by pulling back real Lebesgue measure along the coercion to `ℝ`.
The origin has zero mass, and so has every other single time. Interval masses, monotonicity in the
horizon and restriction to shorter horizons are recorded explicitly for time-product measures used
in stochastic integration, and `TauCeti.Probability.sq_lintegral_timeMeasure_le` is the
Cauchy–Schwarz inequality on a horizon; on `(0, t]` (and `(0, t] × Ω`), cutting off at `(s, ∞)`
agrees almost everywhere with cutting off at `(s, t]`
(`indicator_Ioi_ae_eq_indicator_Ioc_timeMeasure`,
`indicator_Ioi_ae_eq_indicator_Ioc_timeMeasure_prod`). Integrals for time measure are interval
integrals over `(0,T]` (`TauCeti.Probability.integral_timeMeasure`), and integrability against it
is interval integrability (`TauCeti.Probability.integrable_timeMeasure_iff`). A function bounded by
`c` has integral at most `c T` (`TauCeti.Probability.lintegral_timeMeasure_le`). The time integral
`t ↦ ∫_(0,t] g s ds` of a function integrable on every finite horizon is continuous
(`TauCeti.Probability.continuous_integral_timeMeasure`; on one horizon,
`TauCeti.Probability.continuousOn_integral_timeMeasure`) and has bounded variation on each of them
(`TauCeti.Probability.boundedVariationOn_integral_timeMeasure`). Riemann sums of continuous linear
maps, depending continuously on time, at the increments of a time integral converge to a time
integral (`TauCeti.Probability.tendsto_sum_clm_apply_integral_timeMeasure_sub`). Continuous
functions lie
in every `Lᵖ` space of a finite horizon (`Continuous.memLp_timeMeasure`). A function in `Lᵖ` on one
horizon, cut off after it, is in `Lᵖ` on every horizon
(`MeasureTheory.MemLp.indicator_Iic_timeMeasure`). The `L²` inner product with the indicator of an
initial interval is the integral up to its endpoint clipped to the horizon
(`TauCeti.Probability.inner_indicatorConstLp_Iic_timeMeasure`); for the indicators of two initial
intervals it is the smallest of the two endpoints and the horizon
(`TauCeti.Probability.inner_indicatorConstLp_Iic_indicatorConstLp_Iic_timeMeasure`).
A property of almost every time-outcome pair on one horizon holds on every horizon at almost every
pair with a time up to the first (`TauCeti.Probability.ae_timeMeasure_prod_imp_of_ae`). The
integral of a function which is cut off after a time is an integral over a shorter horizon
(`TauCeti.Probability.integral_ite_le_timeMeasure`), and the integral of an integrable function over
an interval `(s, t]` is a difference of two such integrals
(`TauCeti.Probability.integral_indicator_Ioc_timeMeasure`).
The isometry `timeMeasureExtendLp` extends finite-horizon `Lᵖ` functions by zero to
longer horizons. Initial-interval indicator classes depend only on their endpoint
clipped to the horizon; the extension lemmas describe their images. The `L²` inner product of
the extensions of representatives of two functions is the integral of their product up to the
shorter horizon (`TauCeti.Probability.inner_timeMeasureExtendLp`).
Lower integrals over `(0, T]` may be computed with the time reversed
(`TauCeti.Probability.lintegral_sub_coe_timeMeasure`).
For a function on real time, the integral along the coercion is its interval integral
(`TauCeti.Probability.integral_coe_timeMeasure`).
Multiplying the times by `c > 0` stretches the horizon to `c T` and divides the measure by `c`
(`TauCeti.Probability.map_const_mul_timeMeasure`,
`TauCeti.Probability.lintegral_const_mul_timeMeasure`).
Counting times from `t₀` identifies `(t₀, t₀ + T] × E`, with Lebesgue measure in time, with
`(0, T] × E` (`TauCeti.Probability.measurePreserving_add_timeMeasure_prod`).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace Topology

namespace TauCeti.Probability

/-- Lebesgue measure on the finite time horizon `(0,T]`, with no atom at time zero. -/
noncomputable def timeMeasure (T : ℝ≥0) : Measure ℝ≥0 :=
  (Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Ioc 0 T)

/-- The real-Lebesgue pullback defining the finite-horizon time measure. -/
theorem timeMeasure_def (T : ℝ≥0) :
    timeMeasure T = (Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict (Ioc 0 T) :=
  (rfl)

/-- Finite-horizon Lebesgue time `timeMeasure T` equals `TauCeti.nnvolume` restricted to
`(0, T]`. -/
theorem timeMeasure_eq_nnvolume_restrict (T : ℝ≥0) :
    timeMeasure T = TauCeti.nnvolume.restrict (Ioc 0 T) := by
  rw [timeMeasure_def, TauCeti.nnvolume_def]

/-- Every single time has zero mass. -/
instance (T : ℝ≥0) : NullSingletonClass (timeMeasure T) := by
  rw [timeMeasure_eq_nnvolume_restrict]
  infer_instance

/-- The mass of a measurable time set is its real Lebesgue mass within the horizon. -/
theorem timeMeasure_apply (T : ℝ≥0) {s : Set ℝ≥0} (hs : MeasurableSet s) :
    timeMeasure T s = volume (((↑) : ℝ≥0 → ℝ) '' (s ∩ Ioc 0 T)) := by
  rw [timeMeasure_def, Measure.restrict_apply hs,
    (NNReal.isClosedEmbedding_coe.measurableEmbedding).comap_apply]

/-- A time interval has its Lebesgue length, truncated at the horizon. -/
@[simp]
theorem timeMeasure_Ioc (T s t : ℝ≥0) :
    timeMeasure T (Ioc s t) = ENNReal.ofReal ((min t T : ℝ≥0) - (s : ℝ)) := by
  simp [timeMeasure_apply T measurableSet_Ioc, Ioc_inter_Ioc,
    NNReal.image_coe_Ioc, Real.volume_Ioc]

/-- An unordered time interval has the distance between its horizon-clipped endpoints. -/
@[simp]
theorem timeMeasure_uIoc (T s t : ℝ≥0) :
    timeMeasure T (uIoc s t) =
      ENNReal.ofReal |(min s T : ℝ≥0) - (min t T : ℝ≥0)| := by
  wlog hst : s ≤ t generalizing s t
  · simpa only [uIoc_comm, abs_sub_comm] using this t s (le_of_not_ge hst)
  rw [uIoc_of_le hst, timeMeasure_Ioc,
    abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast min_le_min_right T hst))]
  by_cases hsT : s ≤ T
  · rw [min_eq_left hsT]
    congr 1
    ring
  · have htT : T ≤ t := (le_of_not_ge hsT).trans hst
    simp only [min_eq_right (le_of_not_ge hsT), min_eq_right htT, sub_self,
      neg_zero, ENNReal.ofReal_zero]
    exact ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (by exact_mod_cast le_of_not_ge hsT))

/-- The real-valued mass of a half-open interval `(s, t]` under `timeMeasure T` when `s ≤ t`. -/
theorem toReal_timeMeasure_Ioc_of_le (T : ℝ≥0) {s t : ℝ≥0} (hst : s ≤ t) :
    (timeMeasure T (Ioc s t)).toReal = (min t T : ℝ≥0) - (min s T : ℝ≥0) := by
  have hmin : ((min s T : ℝ≥0) : ℝ) ≤ ((min t T : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr (min_le_min_right T hst)
  rw [← Set.uIoc_of_le hst, timeMeasure_uIoc, abs_of_nonpos (sub_nonpos.mpr hmin), neg_sub,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hmin)]

/-- For `s ≤ t ≤ T` the measure of the interval `(s, t]` is its length `t - s`. -/
theorem measureReal_timeMeasure_Ioc_of_le {s t T : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) :
    (timeMeasure T).real (Ioc s t) = t - s := by
  rw [measureReal_def, toReal_timeMeasure_Ioc_of_le T hst, min_eq_left ht,
    min_eq_left (hst.trans ht)]

/-- An initial closed interval has its length clipped at the horizon; time zero is null. -/
@[simp]
theorem timeMeasure_Iic (T t : ℝ≥0) : timeMeasure T (Iic t) = (min t T : ℝ≥0) := by
  rw [timeMeasure_apply T measurableSet_Iic, inter_comm, Ioc_inter_Iic]
  simp [NNReal.image_coe_Ioc, Real.volume_Ioc, min_comm]

/-- The total time mass is the length of the horizon. -/
@[simp]
theorem timeMeasure_univ (T : ℝ≥0) : timeMeasure T univ = T := by
  calc
    timeMeasure T univ = timeMeasure T (Ioc 0 T) := by
      rw [timeMeasure_def, Measure.restrict_apply_univ, Measure.restrict_apply_self]
    _ = T := by simp

/-- The coercion to `ℝ` carries time measure to Lebesgue measure on `(0,T]`. -/
@[simp]
theorem map_coe_timeMeasure (T : ℝ≥0) :
    (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
  rw [timeMeasure_def, ← Measure.comap_coe_nnreal_restrict_Ioc,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe, NNReal.coe_zero,
    Measure.restrict_restrict measurableSet_Ici,
    inter_eq_right.2 (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)]

/-- Multiplying the times by `c ≠ 0` carries the time measure on `(0, T]` to `c⁻¹` times the time
measure on `(0, c T]`. -/
theorem map_const_mul_timeMeasure {c : ℝ≥0} (hc : c ≠ 0) (T : ℝ≥0) :
    (timeMeasure T).map (c * ·) = (c : ℝ≥0∞)⁻¹ • timeMeasure (c * T) := by
  have hc' : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc
  have hc0 : 0 < (c : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have hme := NNReal.isClosedEmbedding_coe.measurableEmbedding
  refine hme.map_injective ?_
  rw [Measure.map_smul _ hme.measurable.aemeasurable, map_coe_timeMeasure,
    Measure.map_map hme.measurable (by fun_prop)]
  have hcomp : ((↑) : ℝ≥0 → ℝ) ∘ (c * ·) = ((c : ℝ) * ·) ∘ ((↑) : ℝ≥0 → ℝ) := by ext; simp
  have hpre : ((c : ℝ) * ·) ⁻¹' Ioc (0 : ℝ) (c * T : ℝ≥0) = Ioc (0 : ℝ) T := by
    simp [preimage_const_mul_Ioc₀ _ _ hc0, hc']
  rw [hcomp, ← Measure.map_map (by fun_prop) hme.measurable, map_coe_timeMeasure, ← hpre,
    ← Measure.restrict_map (by fun_prop) measurableSet_Ioc, Real.map_volume_mul_left hc',
    Measure.restrict_smul, abs_of_pos (inv_pos.2 hc0), ENNReal.ofReal_inv_of_pos hc0,
    ENNReal.ofReal_coe_nnreal]

/-- Rescaling the time by `c ≠ 0` in an integral over a finite horizon. The function need not be
measurable. -/
theorem lintegral_const_mul_timeMeasure {c : ℝ≥0} (hc : c ≠ 0) (T : ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) :
    ∫⁻ s, f (c * s) ∂timeMeasure T = (c : ℝ≥0∞)⁻¹ * ∫⁻ s, f s ∂timeMeasure (c * T) := by
  rw [← (measurableEmbedding_mulLeft₀ hc).lintegral_map, map_const_mul_timeMeasure hc,
    lintegral_smul_measure, smul_eq_mul]

/-- Counting times from `t₀` carries the time measure on `(0, T]` to Lebesgue measure on
`(t₀, t₀ + T]`, on products with `E`. -/
theorem measurePreserving_add_timeMeasure_prod {E : Type*} [MeasurableSpace E] (ν : Measure E)
    (t₀ : ℝ) (T : ℝ≥0) :
    MeasurePreserving (fun z : ℝ≥0 × E ↦ (t₀ + z.1, z.2)) ((timeMeasure T).prod ν)
      (((volume : Measure ℝ).prod ν).restrict (Ioc t₀ (t₀ + T) ×ˢ univ)) := by
  by_cases hν : SFinite ν
  swap
  · -- The product with a measure that is not s-finite is the zero measure.
    exact ⟨by fun_prop, by simp [Measure.prod_eq_zero_of_not_sfinite hν]⟩
  have h₁ : MeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure T) (volume.restrict (Ioc (0 : ℝ) T)) :=
    ⟨by fun_prop, map_coe_timeMeasure T⟩
  have h₂ := (measurePreserving_add_left volume t₀).restrict_preimage
    (measurableSet_Ioc (a := t₀) (b := t₀ + T))
  rw [preimage_const_add_Ioc, sub_self, add_sub_cancel_left] at h₂
  rw [← Measure.restrict_prod_eq_prod_univ]
  exact (h₂.comp h₁).prodMap_of_sfinite_imp (.id ν) id

/-- Null sets of `ℝ × E` are null sets when times are counted from `t₀`. -/
theorem quasiMeasurePreserving_add_timeMeasure_prod {E : Type*} [MeasurableSpace E]
    (ν : Measure E) (t₀ : ℝ) (T : ℝ≥0) :
    QuasiMeasurePreserving (fun z : ℝ≥0 × E ↦ (t₀ + z.1, z.2)) ((timeMeasure T).prod ν)
      ((volume : Measure ℝ).prod ν) :=
  (measurePreserving_add_timeMeasure_prod ν t₀ T).quasiMeasurePreserving.mono_right
    Measure.restrict_le_self.absolutelyContinuous

/-- A function in `Lᵖ` of `ℝ × E` is in `Lᵖ` of `(0, T] × E` when times are counted from `t₀`. -/
theorem _root_.MeasureTheory.MemLp.comp_add_timeMeasure_prod {E F : Type*} [MeasurableSpace E]
    {ν : Measure E} [NormedAddCommGroup F] {f : ℝ × E → F} {p : ℝ≥0∞}
    (hf : MemLp f p ((volume : Measure ℝ).prod ν)) (t₀ : ℝ) (T : ℝ≥0) :
    MemLp (fun z : ℝ≥0 × E ↦ f (t₀ + z.1, z.2)) p ((timeMeasure T).prod ν) :=
  (hf.restrict _).comp_measurePreserving (measurePreserving_add_timeMeasure_prod ν t₀ T)

/-- Reversing the time on a finite horizon: the lower integral of `s ↦ f (T - s)` over `(0, T]` is
the lower integral of `f` over `(0, T)`. The function need not be measurable. -/
theorem lintegral_sub_coe_timeMeasure (T : ℝ≥0) (f : ℝ → ℝ≥0∞) :
    ∫⁻ s : ℝ≥0, f (T - s) ∂timeMeasure T = ∫⁻ u in Ioo 0 (T : ℝ), f u := by
  rw [← NNReal.isClosedEmbedding_coe.measurableEmbedding.lintegral_map fun s : ℝ ↦ f (T - s),
    map_coe_timeMeasure, restrict_Ioc_eq_restrict_Icc, restrict_Ioo_eq_restrict_Icc,
    setLIntegral_Icc_comp_sub_left f, sub_self, sub_zero]

/-- The Cauchy–Schwarz inequality on a finite horizon: the square of a time integral is at most the
length of the horizon times the integral of the square. The function need not be measurable. -/
theorem sq_lintegral_timeMeasure_le (T : ℝ≥0) (f : ℝ≥0 → ℝ≥0∞) :
    (∫⁻ s, f s ∂timeMeasure T) ^ 2 ≤ T * ∫⁻ s, f s ^ 2 ∂timeMeasure T :=
  sq_lintegral_le_mul_lintegral_sq_of_ae_support_subset (N := univ)
    (.of_forall fun _ _ ↦ mem_univ _) (timeMeasure_univ T).le

/-- Integration against time measure is the interval integral over `(0,T]` of the function
extended to real time by truncation at zero. -/
theorem integral_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ≥0)
    (g : ℝ≥0 → E) : ∫ s, g s ∂timeMeasure T = ∫ r in (0 : ℝ)..T, g r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← map_coe_timeMeasure,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp

/-- A function is integrable against time measure exactly when its extension to real time by
truncation at zero is interval integrable on `[0,T]`. -/
theorem integrable_timeMeasure_iff {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0} {g : ℝ≥0 → E} :
    Integrable g (timeMeasure T) ↔ IntervalIntegrable (fun r ↦ g r.toNNReal) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg, IntegrableOn,
    ← map_coe_timeMeasure, NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
  simp [Function.comp_def]

/-- For a function on real time, integration against time measure is the interval integral. -/
theorem integral_coe_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ≥0)
    (g : ℝ → E) : ∫ s : ℝ≥0, g s ∂timeMeasure T = ∫ r in (0 : ℝ)..T, g r := by
  rw [integral_timeMeasure]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le T.coe_nonneg] at hr
  simp only [Real.coe_toNNReal r hr.1]

/-- The time integral `t ↦ ∫_(0,t] g s ds` of a function integrable on every finite horizon is
continuous in its horizon. -/
theorem continuous_integral_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ≥0 → E} (hg : ∀ T, Integrable g (timeMeasure T)) :
    Continuous fun t ↦ ∫ s, g s ∂timeMeasure t := by
  simpa only [timeMeasure_eq_nnvolume_restrict] using
    continuous_integral_Ioc (μ := TauCeti.nnvolume) (a := 0) fun b ↦
      (timeMeasure_eq_nnvolume_restrict b ▸ hg b : Integrable g _)

/-- Finite time horizons have finite time mass. -/
instance (T : ℝ≥0) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by simp⟩

/-- Almost every time lies in the finite horizon, excluding the origin. -/
theorem ae_mem_Ioc_timeMeasure (T : ℝ≥0) : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc 0 T := by
  rw [timeMeasure_def]
  exact ae_restrict_mem measurableSet_Ioc

/-- The time integral `t ↦ ∫_(0,t] g s ds` of a function integrable on the horizon `T` is continuous
in `t ≤ T`. -/
theorem continuousOn_integral_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ≥0 → E} {T : ℝ≥0} (hg : Integrable g (timeMeasure T)) :
    ContinuousOn (fun t ↦ ∫ s, g s ∂timeMeasure t) (Iic T) := by
  simp only [timeMeasure_eq_nnvolume_restrict] at hg ⊢
  exact IntegrableOn.continuousOn_integral_Ioc hg

/-- The time integral `t ↦ ∫_(0,t] g s ds` of a function integrable on the horizon `T` has bounded
variation on `t ≤ T`. -/
theorem boundedVariationOn_integral_timeMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ≥0 → E} {T : ℝ≥0} (hg : Integrable g (timeMeasure T)) :
    BoundedVariationOn (fun t ↦ ∫ s, g s ∂timeMeasure t) (Iic T) := by
  simp only [timeMeasure_eq_nnvolume_restrict] at hg ⊢
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (IntegrableOn.eVariationOn_integral_Ioc_le hg)

/-- Continuous linear maps depending continuously on time, applied to a function integrable on a
finite horizon, give a function integrable on that horizon. -/
theorem integrable_clm_apply_timeMeasure {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] {T : ℝ≥0}
    {φ : ℝ≥0 → E →L[𝕜] F} (hφ : Continuous φ) {g : ℝ≥0 → E} (hg : Integrable g (timeMeasure T)) :
    Integrable (fun s ↦ φ s (g s)) (timeMeasure T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hφ.continuousOn
  exact (ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)).integrable_of_bilin_of_bdd_left C
    hφ.aestronglyMeasurable
    ((ae_mem_Ioc_timeMeasure T).mono fun s hs ↦ hC s ⟨zero_le, hs.2⟩) hg

/-- **Riemann sums against a time integral.** Along grids of `[0, t]` whose mesh tends to zero, the
sums of continuous linear maps `φ`, depending continuously on time and taken at tags in the cells,
applied to the increments of the time integral of `g`, converge to the time integral of `φ s (g s)`
on `(0, t]`. The grids are nondecreasing because each cell contains its tag. -/
theorem tendsto_sum_clm_apply_integral_timeMeasure_sub {κ E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {l : Filter κ} {N : κ → ℕ} {u ξ : κ → ℕ → ℝ≥0} {t : ℝ≥0} {δ : κ → ℝ} {φ : ℝ≥0 → E →L[ℝ] F}
    (hφ : ContinuousOn φ (Icc 0 t)) {g : ℝ≥0 → E} (hg : Integrable g (timeMeasure t))
    (hu0 : ∀ k, u k 0 = 0) (huN : ∀ k, u k (N k) = t)
    (hξ : ∀ k m, m < N k → ξ k m ∈ Icc (u k m) (u k (m + 1)))
    (hmesh : ∀ k m, m < N k → (u k (m + 1) : ℝ) - u k m ≤ δ k) (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ m ∈ Finset.range (N k), φ (ξ k m)
      ((∫ r, g r ∂timeMeasure (u k (m + 1))) - ∫ r, g r ∂timeMeasure (u k m))) l
      (𝓝 (∫ s, φ s (g s) ∂timeMeasure t)) := by
  have hφ' : ContinuousOn (fun r : ℝ ↦ φ r.toNNReal) (Icc 0 t) :=
    hφ.comp continuous_real_toNNReal.continuousOn
      fun r hr ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hr.2⟩
  simpa only [integral_timeMeasure, Real.toNNReal_coe, ContinuousLinearMap.id_apply] using
    hφ'.tendsto_sum_tagged_apply_sub_of_eq_add_integral
      (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) (g := fun x ↦ ∫ r in (0 : ℝ)..x, g r.toNNReal)
      (integrable_timeMeasure_iff.1 hg) (fun x _ ↦ by simp)
      (τ := fun k m ↦ (u k m : ℝ)) (ξ := fun k m ↦ (ξ k m : ℝ)) (fun k ↦ by simp [hu0])
      (fun k ↦ by simp [huN]) (fun k m hm ↦ by exact_mod_cast hξ k m hm) hmesh hδ

/-- Almost every time-outcome pair has its time coordinate in the finite horizon, excluding the
origin. -/
theorem ae_mem_Ioc_timeMeasure_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ≥0) :
    ∀ᵐ p ∂(timeMeasure T).prod P, p.1 ∈ Ioc 0 T :=
  (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
    (ae_mem_Ioc_timeMeasure T)

/-- If the integral of almost every time slice in `(0, t]` is bounded by `c * s ^ k`, then the
integral over `(0, t] × Ω` is at most `c * t ^ (k + 1)`. -/
theorem lintegral_timeMeasure_prod_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℝ≥0 → Ω → ℝ≥0∞} {c : ℝ≥0∞} {k : ℕ} {t : ℝ≥0}
    (hf : ∀ᵐ s ∂timeMeasure t, ∫⁻ ω, f s ω ∂P ≤ c * (s : ℝ≥0∞) ^ k) :
    ∫⁻ p, f p.1 p.2 ∂(timeMeasure t).prod P ≤ c * (t : ℝ≥0∞) ^ (k + 1) := by
  calc ∫⁻ p, f p.1 p.2 ∂(timeMeasure t).prod P
      ≤ ∫⁻ s, ∫⁻ ω, f s ω ∂P ∂timeMeasure t := lintegral_prod_le _
    _ ≤ ∫⁻ _, c * (t : ℝ≥0∞) ^ k ∂timeMeasure t := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_mem_Ioc_timeMeasure t, hf] with s hs h
        exact h.trans (by gcongr; exact_mod_cast hs.2)
    _ = c * (t : ℝ≥0∞) ^ (k + 1) := by rw [lintegral_const, timeMeasure_univ, pow_succ, mul_assoc]

/-- A continuous function on time lies in every `Lᵖ` space of a finite horizon. -/
theorem _root_.Continuous.memLp_timeMeasure {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 → E}
    (hf : Continuous f) (p : ℝ≥0∞) (T : ℝ≥0) : MemLp f p (timeMeasure T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Ioc_timeMeasure T] with s hs using hC s ⟨bot_le, hs.2⟩

/-- A function bounded by `c` on `(0, T]` has integral at most `c T` for the time measure. -/
theorem lintegral_timeMeasure_le {T : ℝ≥0} {f : ℝ≥0 → ℝ≥0∞} {c : ℝ≥0∞}
    (hf : ∀ t ∈ Ioc 0 T, f t ≤ c) : ∫⁻ t, f t ∂timeMeasure T ≤ c * T := by
  calc ∫⁻ t, f t ∂timeMeasure T ≤ ∫⁻ _, c ∂timeMeasure T :=
        lintegral_mono_ae ((ae_mem_Ioc_timeMeasure T).mono hf)
    _ = c * T := by simp

/-- The horizon of length zero carries the zero measure. -/
@[simp]
theorem timeMeasure_zero : timeMeasure 0 = 0 := by
  simp [timeMeasure_def]

/-- Restricting time measure again clips the horizon to the smaller endpoint. -/
@[simp]
theorem timeMeasure_restrict (T S : ℝ≥0) :
    (timeMeasure T).restrict (Ioc 0 S) = timeMeasure (min S T) := by
  rw [timeMeasure_def, Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc]
  simp [timeMeasure_def]

/-- Restricting time measure to a shorter horizon gives that horizon's time measure. -/
theorem timeMeasure_restrict_of_le {S T : ℝ≥0} (hST : S ≤ T) :
    (timeMeasure T).restrict (Ioc 0 S) = timeMeasure S := by
  rw [timeMeasure_restrict, min_eq_left hST]

/-- Time measure on a shorter horizon is dominated by time measure on a longer one. -/
theorem timeMeasure_mono {S T : ℝ≥0} (hST : S ≤ T) : timeMeasure S ≤ timeMeasure T := by
  rw [← timeMeasure_restrict_of_le hST]
  exact Measure.restrict_le_self

/-- Cauchy–Schwarz in time bounds the second moment of a time integral up to `t ≤ T`
by `T` times the integral of the squared norm over `(0, T] × Ω`. -/
theorem lintegral_eNorm_integral_timeMeasure_sq_le {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} [SFinite P]
    {K : ℝ≥0 → Ω → E} {J : Ω → E} {t T : ℝ≥0} (ht : t ≤ T)
    (hJ : J =ᵐ[P] fun ω ↦ ∫ s, K s ω ∂timeMeasure t)
    (hK : AEMeasurable (fun p : ℝ≥0 × Ω ↦ ‖K p.1 p.2‖ₑ ^ 2) ((timeMeasure T).prod P)) :
    ∫⁻ ω, ‖J ω‖ₑ ^ 2 ∂P ≤ T * ∫⁻ p, ‖K p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod P := by
  calc ∫⁻ ω, ‖J ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖∫ s, K s ω ∂timeMeasure t‖ₑ ^ 2 ∂P :=
        lintegral_congr_ae (hJ.fun_comp (fun x : E ↦ ‖x‖ₑ ^ 2))
    _ ≤ ∫⁻ ω, T * ∫⁻ s, ‖K s ω‖ₑ ^ 2 ∂timeMeasure T ∂P := by
        refine lintegral_mono fun ω ↦ ?_
        have h := TauCeti.MeasureTheory.eNorm_integral_sq_le_of_ae_compl_eq_zero
          (μ := timeMeasure t) (S := Set.univ) (g := (K · ω)) (by simp)
        rw [Measure.restrict_univ, timeMeasure_univ] at h
        exact h.trans (mul_le_mul' (by exact_mod_cast ht)
          (lintegral_mono' (timeMeasure_mono ht) le_rfl))
    _ = T * ∫⁻ p, ‖K p.1 p.2‖ₑ ^ 2 ∂(timeMeasure T).prod P := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
          lintegral_prod_symm (fun p : ℝ≥0 × Ω ↦ ‖K p.1 p.2‖ₑ ^ 2) hK]

/-- Restricting time measure to the times up to `S` shortens the horizon to `min S T`; the origin is
null. -/
@[simp]
theorem timeMeasure_restrict_Iic (T S : ℝ≥0) :
    (timeMeasure T).restrict (Iic S) = timeMeasure (min S T) := by
  rw [← timeMeasure_restrict T S]
  refine Measure.restrict_congr_set ?_
  filter_upwards [ae_mem_Ioc_timeMeasure T] with s hs
  exact ⟨fun h ↦ ⟨hs.1, h⟩, fun h ↦ h.2⟩

/-- Integrating a function which is cut off after `S` shortens the horizon to `min S T`. -/
theorem integral_ite_le_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ≥0 → E) (S T : ℝ≥0) :
    ∫ s, (if s ≤ S then g s else 0) ∂timeMeasure T = ∫ s, g s ∂timeMeasure (min S T) := by
  rw [← timeMeasure_restrict_Iic, ← integral_indicator measurableSet_Iic]
  simp only [indicator_apply, mem_Iic]

/-- For `s ≤ t` the integral over `(s, t]`, within the horizon `T`, of a function which is
integrable up to `min t T` is the difference of its integrals up to `min t T` and up to
`min s T`. -/
theorem integral_indicator_Ioc_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ≥0 → E} {s t T : ℝ≥0} (hst : s ≤ t) (hg : Integrable g (timeMeasure (min t T))) :
    ∫ r, (Ioc s t).indicator g r ∂timeMeasure T =
      ∫ r, g r ∂timeMeasure (min t T) - ∫ r, g r ∂timeMeasure (min s T) := by
  rw [← timeMeasure_restrict_Iic] at hg
  rw [integral_indicator measurableSet_Ioc, ← Iic_sdiff_Iic,
    setIntegral_sdiff measurableSet_Iic hg (Iic_subset_Iic.2 hst),
    timeMeasure_restrict_Iic, timeMeasure_restrict_Iic]

/-- A property which holds at almost every time-outcome pair on the horizon `T` holds, on every
horizon `U`, at almost every pair whose time is at most `T`. -/
theorem ae_timeMeasure_prod_imp_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℝ≥0} {q : ℝ≥0 × Ω → Prop} (h : ∀ᵐ p ∂(timeMeasure T).prod P, q p) (U : ℝ≥0) :
    ∀ᵐ p ∂(timeMeasure U).prod P, p.1 ≤ T → q p := by
  by_cases hP : SFinite P
  swap
  · simp [Measure.prod_eq_zero_of_not_sfinite hP]
  have hle : ((timeMeasure U).prod P).restrict (Iic T ×ˢ univ) ≤ (timeMeasure T).prod P := by
    rw [← Measure.restrict_prod_eq_prod_univ, timeMeasure_restrict_Iic]
    gcongr
    exact timeMeasure_mono (min_le_left _ _)
  filter_upwards [(ae_restrict_iff' (measurableSet_Iic.prod .univ)).1
    ((Measure.absolutelyContinuous_of_le hle).ae_le h)] with p hp hpT
  exact hp (mk_mem_prod hpT (mem_univ _))

/-- A function in `Lᵖ` on the horizon `T` is, once cut off after `T`, in `Lᵖ` on every horizon. -/
theorem _root_.MeasureTheory.MemLp.indicator_Iic_timeMeasure {E : Type*} [TopologicalSpace E]
    [ESeminormedAddMonoid E] {p : ℝ≥0∞} {T : ℝ≥0} {f : ℝ≥0 → E} (hf : MemLp f p (timeMeasure T))
    (S : ℝ≥0) : MemLp ((Iic T).indicator f) p (timeMeasure S) := by
  refine (memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet).2 ?_
  rw [timeMeasure_restrict_Iic]
  exact hf.mono_measure (timeMeasure_mono (min_le_left _ _))

/-- The `L²` inner product over the horizon `T` with the indicator of the times up to `t` is the
integral up to `min t T`. -/
theorem inner_indicatorConstLp_Iic_timeMeasure {𝕜 : Type*} [RCLike 𝕜] {T : ℝ≥0}
    (f : Lp 𝕜 2 (timeMeasure T)) (t : ℝ≥0) :
    ⟪indicatorConstLp 2 (measurableSet_Iic (a := t)) (measure_ne_top (timeMeasure T) _) (1 : 𝕜),
      f⟫_𝕜 = ∫ s, f s ∂timeMeasure (min t T) := by
  rw [L2.inner_indicatorConstLp_one, timeMeasure_restrict_Iic]

/-- The `L²` inner product over the horizon `T` of the indicators of the times up to `s` and up to
`t` is `min (min s t) T`. -/
theorem inner_indicatorConstLp_Iic_indicatorConstLp_Iic_timeMeasure {𝕜 : Type*} [RCLike 𝕜]
    (T s t : ℝ≥0) :
    ⟪indicatorConstLp 2 (measurableSet_Iic (a := s)) (measure_ne_top (timeMeasure T) _) (1 : 𝕜),
      indicatorConstLp 2 (measurableSet_Iic (a := t)) (measure_ne_top (timeMeasure T) _)
        (1 : 𝕜)⟫_𝕜 = ((min (min s t) T : ℝ≥0) : ℝ) := by
  rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one, Iic_inter_Iic, measureReal_def,
    timeMeasure_Iic, ENNReal.coe_toReal]

/-- On the finite horizon `(0, t]`, cutting off at `(s, ∞)` agrees almost everywhere with cutting
off at `(s, t]`. -/
theorem indicator_Ioi_ae_eq_indicator_Ioc_timeMeasure {E : Type*} [Zero E]
    (f : ℝ≥0 → E) (s t : ℝ≥0) :
    (Ioi s).indicator f =ᵐ[timeMeasure t] (Ioc s t).indicator f := by
  filter_upwards [ae_mem_Ioc_timeMeasure t] with u hu
  by_cases hus : s < u <;> simp [hus, hu.2]

/-- On `(0, t] × Ω`, cutting off a process in time at `(s, ∞)` agrees
`(timeMeasure t).prod P`-almost everywhere with cutting it off at `(s, t]`, for any measure
`P`. -/
theorem indicator_Ioi_ae_eq_indicator_Ioc_timeMeasure_prod {Ω E : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [Zero E]
    (H : ℝ≥0 → Ω → E) (s t : ℝ≥0) :
    (fun p : ℝ≥0 × Ω ↦ (Ioi s).indicator (H · p.2) p.1) =ᵐ[(timeMeasure t).prod P]
      fun p : ℝ≥0 × Ω ↦ (Ioc s t).indicator (H · p.2) p.1 := by
  filter_upwards [ae_mem_Ioc_timeMeasure_prod P t] with p hp
  by_cases hps : s < p.1 <;> simp [hps, hp.2]

/-- Initial-interval indicator classes only depend on the endpoint clipped to the horizon. -/
theorem indicatorConstLp_Iic_min_timeMeasure {E : Type*} [NormedAddCommGroup E]
    (p : ℝ≥0∞) (T t : ℝ≥0) (c : E) :
    indicatorConstLp (μ := timeMeasure T) p (measurableSet_Iic (a := min t T))
        (measure_ne_top _ _) c =
      indicatorConstLp p (measurableSet_Iic (a := t)) (measure_ne_top _ _) c := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (μ := timeMeasure T) (p := p)
    (hs := measurableSet_Iic (a := t)) (hμs := measure_ne_top _ _) (c := c),
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := p)
      (hs := measurableSet_Iic (a := min t T)) (hμs := measure_ne_top _ _) (c := c),
    ae_mem_Ioc_timeMeasure T] with u ht hm hu
  rw [ht, hm]
  simp only [indicator_apply, mem_Iic, le_min_iff, hu.2, and_true]

section ExtendLp

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E] {p : ℝ≥0∞} [Fact (1 ≤ p)] {S T U : ℝ≥0}

variable (𝕜) in
/-- Extend a finite-horizon `Lᵖ` function by zero to a longer horizon, isometrically. -/
noncomputable def timeMeasureExtendLp (hST : S ≤ T) :
    Lp E p (timeMeasure S) →ₗᵢ[𝕜] Lp E p (timeMeasure T) :=
  extendByZeroLpₗᵢ 𝕜 (Measure.comap ((↑) : ℝ≥0 → ℝ) volume)
    measurableSet_Ioc.nullMeasurableSet (Ioc_subset_Ioc_right hST)

/-- The horizon extension agrees `timeMeasure T`-almost everywhere with `f` on
`(0,S]`, extended by zero outside that interval. -/
theorem coeFn_timeMeasureExtendLp (hST : S ≤ T) (f : Lp E p (timeMeasure S)) :
    ⇑(timeMeasureExtendLp 𝕜 hST f) =ᵐ[timeMeasure T] (Ioc 0 S).indicator ⇑f := by
  exact coeFn_extendByZeroLpₗᵢ 𝕜 measurableSet_Ioc.nullMeasurableSet
    (Ioc_subset_Ioc_right hST) f

/-- Extending to the same horizon is the identity. -/
@[simp]
theorem timeMeasureExtendLp_self (f : Lp E p (timeMeasure S)) :
    timeMeasureExtendLp 𝕜 le_rfl f = f :=
  extendByZeroLpₗᵢ_self 𝕜 measurableSet_Ioc.nullMeasurableSet f

/-- Two successive horizon extensions equal the direct extension. -/
@[simp]
theorem timeMeasureExtendLp_timeMeasureExtendLp (hST : S ≤ T) (hTU : T ≤ U)
    (f : Lp E p (timeMeasure S)) :
    timeMeasureExtendLp 𝕜 hTU (timeMeasureExtendLp 𝕜 hST f) =
      timeMeasureExtendLp 𝕜 (hST.trans hTU) f :=
  extendByZeroLpₗᵢ_extendByZeroLpₗᵢ 𝕜 measurableSet_Ioc.nullMeasurableSet
    measurableSet_Ioc.nullMeasurableSet
    (Ioc_subset_Ioc_right hST) (Ioc_subset_Ioc_right hTU) f

/-- The horizon extension restricts back to the original function almost everywhere. -/
theorem coeFn_timeMeasureExtendLp_restrict (hST : S ≤ T) (f : Lp E p (timeMeasure S)) :
    ⇑(timeMeasureExtendLp 𝕜 hST f) =ᵐ[timeMeasure S] ⇑f :=
  coeFn_extendByZeroLpₗᵢ_restrict 𝕜 measurableSet_Ioc.nullMeasurableSet (Ioc_subset_Ioc_right hST) f

/-- Any almost-everywhere representative can be used in the zero-extension formula. -/
theorem coeFn_timeMeasureExtendLp_of_ae_eq (hST : S ≤ T)
    {f : Lp E p (timeMeasure S)} {h : ℝ≥0 → E} (hf : ⇑f =ᵐ[timeMeasure S] h) :
    ⇑(timeMeasureExtendLp 𝕜 hST f) =ᵐ[timeMeasure T] (Ioc 0 S).indicator h :=
  (coeFn_timeMeasureExtendLp hST f).trans
    (ae_restrict_of_ae ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioc).mp hf))

/-- Extending an initial-interval indicator clips its endpoint to the shorter horizon. -/
@[simp]
theorem timeMeasureExtendLp_indicatorConstLp_Iic (hST : S ≤ T) (t : ℝ≥0) (c : E) :
    timeMeasureExtendLp 𝕜 hST
        (indicatorConstLp p (measurableSet_Iic (a := t)) (measure_ne_top _ _) c) =
      indicatorConstLp p (measurableSet_Iic (a := min t S)) (measure_ne_top _ _) c := by
  apply Lp.ext
  filter_upwards [coeFn_timeMeasureExtendLp_of_ae_eq (𝕜 := 𝕜) hST
    (indicatorConstLp_coeFn (p := p) (hs := measurableSet_Iic (a := t))
      (hμs := measure_ne_top _ _) (c := c)),
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := p)
      (hs := measurableSet_Iic (a := min t S)) (hμs := measure_ne_top _ _) (c := c),
    ae_mem_Ioc_timeMeasure T] with u he hc hu
  rw [he, hc]
  simp only [indicator_apply, mem_Ioc, mem_Iic, le_min_iff, hu.1, true_and]
  by_cases hS : u ≤ S <;> by_cases ht : u ≤ t <;> simp [hS, ht]

/-- Extending an interval indicator clips its upper endpoint to the shorter horizon. -/
@[simp]
theorem timeMeasureExtendLp_indicatorConstLp_Ioc (hST : S ≤ T) (s t : ℝ≥0) (c : E) :
    timeMeasureExtendLp 𝕜 hST
        (indicatorConstLp p (measurableSet_Ioc (a := s) (b := t)) (measure_ne_top _ _) c) =
      indicatorConstLp p (measurableSet_Ioc (a := s) (b := min t S))
        (measure_ne_top _ _) c := by
  apply Lp.ext
  filter_upwards [coeFn_timeMeasureExtendLp_of_ae_eq (𝕜 := 𝕜) hST
    (indicatorConstLp_coeFn (p := p) (hs := measurableSet_Ioc (a := s) (b := t))
      (hμs := measure_ne_top _ _) (c := c)),
    indicatorConstLp_coeFn (μ := timeMeasure T) (p := p)
      (hs := measurableSet_Ioc (a := s) (b := min t S))
      (hμs := measure_ne_top _ _) (c := c)] with u he hc
  rw [he, hc, indicator_indicator, Ioc_inter_Ioc]
  simp [min_comm]

end ExtendLp

/-- The inner product of the extensions of square-integrable representatives of `k` and `l` to a
common horizon is the integral of `k * l` up to the smaller of their horizons. -/
theorem inner_timeMeasureExtendLp {k : ℝ≥0 → ℝ} {S S' T : ℝ≥0} (hS : S ≤ T)
    (hS' : S' ≤ T) {f : Lp ℝ 2 (timeMeasure S)} {f' : Lp ℝ 2 (timeMeasure S')}
    {l : ℝ≥0 → ℝ} (hf : f =ᵐ[timeMeasure S] k) (hf' : f' =ᵐ[timeMeasure S'] l) :
    ⟪timeMeasureExtendLp ℝ hS f, timeMeasureExtendLp ℝ hS' f'⟫_ℝ =
      ∫ s, k s * l s ∂timeMeasure (min S S') := by
  rw [L2.inner_def, ← timeMeasure_restrict_of_le (min_le_of_left_le hS),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_timeMeasureExtendLp_of_ae_eq (𝕜 := ℝ) hS hf,
    coeFn_timeMeasureExtendLp_of_ae_eq (𝕜 := ℝ) hS' hf'] with s hs hs'
  rw [hs, hs', RCLike.inner_apply, conj_trivial]
  by_cases h : s ∈ Ioc 0 S <;> by_cases h' : s ∈ Ioc 0 S' <;>
    simp_all [mem_Ioc, le_min_iff, mul_comm]

end TauCeti.Probability
