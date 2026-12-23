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
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Lebesgue time measure on a finite nonnegative horizon

`TauCeti.Probability.timeMeasure T` is Lebesgue measure on `(0,T]` in nonnegative real
time, obtained by pulling back real Lebesgue measure along the coercion to `ℝ`.
The origin has zero mass. Interval masses, monotonicity in the horizon and restriction to
shorter horizons are recorded explicitly for time-product measures used in stochastic
integration; on `(0, t]` (and `(0, t] × Ω`), cutting off at `(s, ∞)` agrees almost everywhere
with cutting off at `(s, t]` (`indicator_Ioi_ae_eq_indicator_Ioc_timeMeasure`,
`indicator_Ioi_ae_eq_indicator_Ioc_timeMeasure_prod`). Integrals for time measure are interval
integrals over `(0,T]` (`TauCeti.Probability.integral_timeMeasure`), so the time integral
`t ↦ ∫_(0,t] g s ds` of a function integrable on every finite horizon is continuous
(`TauCeti.Probability.continuous_integral_timeMeasure`), and continuous functions lie
in every `Lᵖ` space of a finite horizon (`Continuous.memLp_timeMeasure`).
The isometry `timeMeasureExtendLp` extends finite-horizon `Lᵖ` functions by zero to
longer horizons. Initial-interval indicator classes depend only on their endpoint
clipped to the horizon; the extension lemmas describe their images. The `L²` inner product of
the extensions of two representatives of one function is the integral of its square up to the
shorter horizon (`TauCeti.Probability.inner_timeMeasureExtendLp`).
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal InnerProductSpace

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

/-- Pushed forward to real time, time measure on `(0,T]` is real Lebesgue measure on `(0,T]`. -/
theorem map_coe_timeMeasure (T : ℝ≥0) :
    (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc 0 T = Ioc 0 T := by ext; simp
  rw [timeMeasure_eq_nnvolume_restrict, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.restrict_map, TauCeti.map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 fun _ hx ↦ (mem_Ioc.1 hx).1.le]

/-- Integration against time measure is the interval integral over `(0,T]` of the function
extended to real time by truncation at zero. -/
theorem integral_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ≥0)
    (g : ℝ≥0 → E) : ∫ s, g s ∂timeMeasure T = ∫ r in (0 : ℝ)..T, g r.toNNReal := by
  rw [intervalIntegral.integral_of_le T.coe_nonneg, ← map_coe_timeMeasure,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
  simp

/-- A function is integrable for time measure on `(0,T]` if and only if, extended to real time
by truncation at zero, it is interval integrable on `[0,T]`. -/
theorem integrable_timeMeasure_iff {E : Type*} [NormedAddCommGroup E] {g : ℝ≥0 → E} {T : ℝ≥0} :
    Integrable g (timeMeasure T) ↔ IntervalIntegrable (fun r : ℝ ↦ g r.toNNReal) volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg, IntegrableOn,
    ← map_coe_timeMeasure, NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff]
  simp [Function.comp_def]

/-- The time integral `t ↦ ∫_(0,t] g s ds` of a function integrable on every finite horizon is
continuous in its horizon. -/
theorem continuous_integral_timeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ≥0 → E} (hg : ∀ T, Integrable g (timeMeasure T)) :
    Continuous fun t ↦ ∫ s, g s ∂timeMeasure t := by
  simp_rw [integral_timeMeasure]
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (integrable_timeMeasure_iff.1 (hg (t + 1))) left_mem_uIcc
  refine (hc.comp NNReal.continuous_coe.continuousOn fun s hs ↦ ?_).continuousAt
    (Iic_mem_nhds (lt_add_one t))
  rw [uIcc_of_le (t + 1).coe_nonneg]
  exact ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩

/-- Finite time horizons have finite time mass. -/
instance (T : ℝ≥0) : IsFiniteMeasure (timeMeasure T) :=
  ⟨by simp⟩

/-- Almost every time lies in the finite horizon, excluding the origin. -/
theorem ae_mem_Ioc_timeMeasure (T : ℝ≥0) : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc 0 T := by
  rw [timeMeasure_def]
  exact ae_restrict_mem measurableSet_Ioc

/-- Almost every time-outcome pair has its time coordinate in the finite horizon, excluding the
origin. -/
theorem ae_mem_Ioc_timeMeasure_prod {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℝ≥0) :
    ∀ᵐ p ∂(timeMeasure T).prod P, p.1 ∈ Ioc 0 T :=
  (Measure.quasiMeasurePreserving_fst (μ := timeMeasure T) (ν := P)).ae
    (ae_mem_Ioc_timeMeasure T)

/-- A continuous function on time lies in every `Lᵖ` space of a finite horizon. -/
theorem _root_.Continuous.memLp_timeMeasure {E : Type*} [NormedAddCommGroup E] {f : ℝ≥0 → E}
    (hf : Continuous f) (p : ℝ≥0∞) (T : ℝ≥0) : MemLp f p (timeMeasure T) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
    hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_mem_Ioc_timeMeasure T] with s hs using hC s ⟨bot_le, hs.2⟩

/-- The horizon of length zero carries the zero measure. -/
@[simp]
theorem timeMeasure_zero : timeMeasure 0 = 0 := by
  simp [timeMeasure_def]

/-- The initial time carries no mass, independently of the horizon. -/
@[simp]
theorem timeMeasure_singleton_zero (T : ℝ≥0) : timeMeasure T {0} = 0 := by
  simp [timeMeasure_apply T (measurableSet_singleton 0)]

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

/-- The inner product of the extensions of two square-integrable representatives of `k` to a
common horizon is the integral of `k²` up to the smaller of their horizons. -/
theorem inner_timeMeasureExtendLp {k : ℝ≥0 → ℝ} {S S' T : ℝ≥0} (hS : S ≤ T)
    (hS' : S' ≤ T) {f : Lp ℝ 2 (timeMeasure S)} {f' : Lp ℝ 2 (timeMeasure S')}
    (hf : f =ᵐ[timeMeasure S] k) (hf' : f' =ᵐ[timeMeasure S'] k) :
    ⟪timeMeasureExtendLp ℝ hS f, timeMeasureExtendLp ℝ hS' f'⟫_ℝ =
      ∫ s, k s ^ 2 ∂timeMeasure (min S S') := by
  rw [L2.inner_def, ← timeMeasure_restrict_of_le (min_le_of_left_le hS),
    ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_timeMeasureExtendLp_of_ae_eq (𝕜 := ℝ) hS hf,
    coeFn_timeMeasureExtendLp_of_ae_eq (𝕜 := ℝ) hS' hf'] with s hs hs'
  rw [hs, hs', RCLike.inner_apply, conj_trivial]
  by_cases h : s ∈ Ioc 0 S <;> by_cases h' : s ∈ Ioc 0 S' <;>
    simp_all [sq, mem_Ioc, le_min_iff, mul_comm]

end TauCeti.Probability
