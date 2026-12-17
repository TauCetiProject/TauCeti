/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Normed.Group.Bounded

public import TauCeti.Dynamics.Ergodic.Action.GenericPoint
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import TauCeti.Topology.Algebra.GroupAction.CompactSupport
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Limits of time average probabilities

Tightness prevents escape of mass. Every weak limit is invariant under the
flow. Control of the time spent in open sets passes to these limits.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace MulAction

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {q : ℝ → X}

/-- The probability obtained by averaging along a trajectory for time `T`.
For nonpositive times we use the initial point. -/
noncomputable def timeAverageProbability (hq : Continuous q) (T : ℝ) :
    ProbabilityMeasure X :=
  if h : 0 < T then ⟨timeAverageMeasure q T, isProbabilityMeasure_timeAverageMeasure hq h⟩
  else ⟨Measure.dirac (q 0), inferInstance⟩

theorem timeAverageProbability_toMeasure (hq : Continuous q) {T : ℝ} (hT : 0 < T) :
    (timeAverageProbability hq T : Measure X) = timeAverageMeasure q T := by
  simp [timeAverageProbability, hT]

/-- The measures at bounded positive times are supported on a compact
initial segment of the trajectory. -/
theorem timeAverageProbability_compl_eq_zero (hq : Continuous q) {K : Set X}
    (hm : MeasurableSet K) {T A : ℝ} (hA : 0 ≤ A) (hT : T ≤ A)
    (hs : ∀ t ∈ Icc 0 A, q t ∈ K) :
    (timeAverageProbability hq T : Measure X) Kᶜ = 0 := by
  by_cases ht : 0 < T
  · have he : Ioc 0 T ∩ q ⁻¹' Kᶜ = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro t ⟨ht', h⟩
      exact h (hs t ⟨ht'.1.le, ht'.2.trans hT⟩)
    rw [timeAverageProbability_toMeasure hq ht, timeAverageMeasure_def,
      Measure.map_apply hq.measurable hm.compl, ProbabilityTheory.cond_apply measurableSet_Ioc,
      he, measure_empty, mul_zero]
  have he : (timeAverageProbability hq T : Measure X) = Measure.dirac (q 0) := by
    simp [timeAverageProbability, ht]
  rw [he, Measure.dirac_apply' _ hm.compl, indicator_of_notMem (notMem_compl_iff.mpr
    (hs 0 ⟨le_rfl, hA⟩))]

section Compactness

variable [T2Space X]

/-- Eventual control outside compact sets suffices for tightness of the entire
family of time averages. -/
theorem isCompact_closure_timeAverageProbability (hq : Continuous q)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ᶠ T in atTop, timeAverageMeasure q T Kᶜ ≤ ENNReal.ofReal ε) :
    IsCompact (closure (range (timeAverageProbability hq))) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨r, _, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  obtain ⟨K, hk, h⟩ := ht r (ENNReal.ofReal_pos.mp hr)
  obtain ⟨A, hA⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop 0))
  let L := K ∪ q '' Icc 0 A
  have hl : IsCompact L := hk.union (isCompact_Icc.image hq)
  refine ⟨L, hl, ?_⟩
  rintro _ ⟨_, ⟨T, rfl⟩, rfl⟩
  rcases le_total T A with ht' | ht'
  · have h0 := timeAverageProbability_compl_eq_zero hq hl.isClosed.measurableSet
      (hA A le_rfl).2.le ht' (fun t ht ↦ Or.inr ⟨t, ht, rfl⟩)
    exact h0.trans_le hε.le
  rw [timeAverageProbability_toMeasure hq (hA T ht').2]
  exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans
    ((hA T ht').1.trans hrε.le)

/-- With no escape of mass, identifying all weak limits suffices for
convergence of the real time averages. -/
theorem tendsto_timeAverageProbability_of_unique_limit (hq : Continuous q)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ᶠ T in atTop, timeAverageMeasure q T Kᶜ ≤ ENNReal.ofReal ε)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (h : ∀ {l : Filter ℝ} [l.NeBot], l ≤ atTop → ∀ ν : ProbabilityMeasure X,
      Tendsto (timeAverageProbability hq) l (𝓝 ν) → (ν : Measure X) = μ) :
    Tendsto (timeAverageProbability hq) atTop (𝓝 ⟨μ, inferInstance⟩) := by
  refine (isCompact_closure_timeAverageProbability hq ht).tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun t ↦ subset_closure (mem_range_self t)) ?_
  intro ν _ hn
  have : (comap (timeAverageProbability hq) (𝓝 ν) ⊓ atTop).NeBot :=
    neBot_inf_comap_iff_map'.mpr hn
  exact Subtype.ext (h inf_le_right ν (tendsto_comap.mono_left inf_le_left))

end Compactness

variable {l : Filter ℝ} {ν : ProbabilityMeasure X} {hq : Continuous q}

/-- Along a filter of times tending to infinity, weak convergence gives the
usual integral formula for every bounded continuous test. -/
theorem tendsto_intervalAverage_of_tendsto (hl : l ≤ atTop)
    (h : Tendsto (timeAverageProbability hq) l (𝓝 ν)) (f : X →ᵇ ℝ) :
    Tendsto (fun T ↦ (∫ t in (0 : ℝ)..T, f (q t)) / T) l
      (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f).congr'
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono hl] with T ht
  rw [timeAverageProbability_toMeasure hq ht]
  exact integral_timeAverageMeasure hq ht (show Continuous (f : X → ℝ) from f.continuous)

variable [HasOuterApproxClosed X] [l.NeBot]

/-- An eventual upper bound on an open set passes to a weak limit. -/
theorem measure_open_le_of_tendsto (hl : l ≤ atTop)
    (h : Tendsto (timeAverageProbability hq) l (𝓝 ν)) {U : Set X} (ho : IsOpen U)
    {c : ℝ≥0∞} (hb : ∀ᶠ T in atTop, timeAverageMeasure q T U ≤ c) :
    (ν : Measure X) U ≤ c := by
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h ho).trans
    (liminf_le_of_frequently_le ?_)
  apply Eventually.frequently
  filter_upwards [hb.filter_mono hl, (eventually_gt_atTop (0 : ℝ)).filter_mono hl] with T ht ht'
  rwa [timeAverageProbability_toMeasure hq ht']

/-- A weak limit assigns zero mass to any set with open neighborhoods that
the trajectory visits for arbitrarily small fractions of time. -/
theorem measure_zero_of_tendsto_of_avoidance (hl : l ≤ atTop)
    (h : Tendsto (timeAverageProbability hq) l (𝓝 ν)) {S : Set X}
    (hS : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧
      ∀ᶠ T in atTop, timeAverageMeasure q T U ≤ ENNReal.ofReal ε) :
    (ν : Measure X) S = 0 := by
  by_contra! hne
  obtain ⟨r, _, hr, hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_of_ne_zero hne)
  obtain ⟨U, ho, hsu, hb⟩ := hS r (ENNReal.ofReal_pos.mp hr)
  exact hr'.not_ge ((measure_mono hsu).trans (measure_open_le_of_tendsto hl h ho hb))

/-- Every weak limit is supported on the closure of the trajectory. -/
theorem support_subset_closure_range_of_tendsto (hl : l ≤ atTop)
    (h : Tendsto (timeAverageProbability hq) l (𝓝 ν)) :
    (ν : Measure X).support ⊆ closure (range q) := by
  apply Measure.support_subset_of_isClosed isClosed_closure
  apply nonpos_iff_eq_zero.mp
  apply measure_open_le_of_tendsto hl h isClosed_closure.isOpen_compl
  exact Eventually.of_forall fun T ↦ (timeAverageMeasure_compl_eq_zero hq
    isClosed_closure.measurableSet subset_closure T).le

variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
  [ContinuousSMul G X] {u : ℝ → G} {x : X}

/-- Every weak limit of averages over a one-parameter group preserves each
time translation of the flow. -/
theorem measurePreserving_of_tendsto_timeAverageProbability (hu : Continuous u)
    (hmul : ∀ s t, u (s + t) = u s * u t) (hl : l ≤ atTop)
    (h : Tendsto (timeAverageProbability (q := fun t ↦ u t • x)
      (hu.smul continuous_const)) l (𝓝 ν)) (s : ℝ) :
    MeasurePreserving (u s • ·) (ν : Measure X) (ν : Measure X) := by
  have hm : Measurable (u s • · : X → X) := measurable_const_smul _
  refine ⟨hm, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  have hf : Continuous (f : X → ℝ) := f.continuous
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  let F := f.compContinuous (⟨(u s • ·), continuous_const_smul _⟩ : C(X, X))
  have h₁ := tendsto_intervalAverage_of_tendsto hl h F
  have h₂ := tendsto_intervalAverage_of_tendsto hl h f
  have hlim : Tendsto (fun T ↦ 2 * (‖f‖ * |s|) / T) l (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).mono_left hl
  refine dist_eq_zero.mp (le_antisymm ?_ dist_nonneg)
  apply le_of_tendsto_of_tendsto (h₁.dist h₂) hlim
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono hl] with T ht
  have he : ∀ t, F (u t • x) = f (u t • u s • x) := by
    intro t
    change f (u s • u t • x) = _
    rw [← mul_smul, ← mul_smul, ← hmul, add_comm, hmul]
  simp_rw [he]
  exact dist_timeAverage_smul_le hu hmul hf f.norm_coe_le_norm ht s x

omit [HasOuterApproxClosed X] in
/-- Weak convergence of the averages makes the starting point generic. -/
theorem isGeneric_of_tendsto_timeAverageProbability (hu : Continuous u)
    (h : Tendsto (timeAverageProbability (q := fun t ↦ u t • x)
      (hu.smul continuous_const)) atTop (𝓝 ν)) :
    IsGeneric u (ν : Measure X) x := by
  intro f hf hk
  obtain ⟨C, hc⟩ := hk.exists_bound_of_continuous hf
  let F : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (C + C)
    (fun a b ↦ (dist_le_norm_add_norm _ _).trans (add_le_add (hc a) (hc b)))
  exact tendsto_intervalAverage_of_tendsto le_rfl h F

end MulAction
