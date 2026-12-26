/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.EmpiricalMeasure.Flow.Basic
public import Mathlib.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Limits of empirical probabilities

`TauCeti.isCompact_closure_range_flowEmpiricalProbability` gives compactness under
tightness at large times. Every weak limit gives mass zero to sets that satisfy
the open neighborhood bounds in `TauCeti.measure_eq_zero_of_tendsto_flowEmpiricalProbability`.

Every weak limit has support in the closure of the trajectory.
By `TauCeti.measurePreserving_of_tendsto_flowEmpiricalProbability`, each continuous
map that shifts time along the trajectory preserves this limit.

Under tightness at large times, the empirical probabilities converge weakly
if all their weak limits agree.

## References

* Nimish A. Shah, *Unipotent Flows on Homogeneous Spaces*, PhD thesis (1994),
  Theorem 2.29 and its proof, pp. 29–30, on probability limits and invariance.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal BoundedContinuousFunction

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {q : ℝ → X}

section Compactness

variable [T2Space X]

/-- Eventual control outside compact sets makes the family of empirical
probabilities relatively compact. -/
theorem isCompact_closure_range_flowEmpiricalProbability (hq : Continuous q)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ᶠ T in atTop, flowEmpiricalMeasure q T Kᶜ ≤ ENNReal.ofReal ε) :
    IsCompact (closure (range (flowEmpiricalProbability q hq.measurable))) := by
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
  · have h0 := flowEmpiricalProbability_compl_eq_zero hq.measurable hl.isClosed.measurableSet
      (hA A le_rfl).2.le ht' (fun t ht ↦ Or.inr ⟨t, ht, rfl⟩)
    exact h0.trans_le hε.le
  rw [toMeasure_flowEmpiricalProbability hq.measurable (hA T ht').2]
  exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans
    ((hA T ht').1.trans hrε.le)

/-- With no escape of mass, identifying all weak limits suffices for
weak convergence of the empirical probabilities. -/
theorem tendsto_flowEmpiricalProbability_of_unique_limit (hq : Continuous q)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ K : Set X, IsCompact K ∧
      ∀ᶠ T in atTop, flowEmpiricalMeasure q T Kᶜ ≤ ENNReal.ofReal ε)
    (μ : Measure X) [IsProbabilityMeasure μ]
    (h : ∀ {l : Filter ℝ} [l.NeBot], l ≤ atTop → ∀ ν : ProbabilityMeasure X,
      Tendsto (flowEmpiricalProbability q hq.measurable) l (𝓝 ν) → (ν : Measure X) = μ) :
    Tendsto (flowEmpiricalProbability q hq.measurable) atTop (𝓝 ⟨μ, inferInstance⟩) := by
  have hc := isCompact_closure_range_flowEmpiricalProbability hq ht
  refine hc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun t ↦ subset_closure (mem_range_self t)) ?_
  intro ν _ hn
  have : (comap (flowEmpiricalProbability q hq.measurable) (𝓝 ν) ⊓ atTop).NeBot :=
    neBot_inf_comap_iff_map'.mpr hn
  exact Subtype.ext (h inf_le_right ν (tendsto_comap.mono_left inf_le_left))

end Compactness

variable {l : Filter ℝ} {ν : ProbabilityMeasure X} {hq : Measurable q}

/-- Along a filter of times tending to infinity, weak convergence gives the
usual integral formula for every bounded continuous test. -/
theorem tendsto_intervalAverage_of_tendsto_flowEmpiricalProbability (hl : l ≤ atTop)
    (h : Tendsto (flowEmpiricalProbability q hq) l (𝓝 ν)) (f : X →ᵇ ℝ) :
    Tendsto (fun T ↦ ⨍ t in (0 : ℝ)..T, f (q t)) l
      (𝓝 (∫ x, f x ∂(ν : Measure X))) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h f).congr'
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono hl] with T ht
  rw [toMeasure_flowEmpiricalProbability hq ht]
  exact integral_flowEmpiricalMeasure hq ht.le f.continuous.measurable

variable [HasOuterApproxClosed X] [l.NeBot]

/-- An eventual upper bound on an open set passes to a weak limit. -/
theorem measure_le_of_tendsto_flowEmpiricalProbability (hl : l ≤ atTop)
    (h : Tendsto (flowEmpiricalProbability q hq) l (𝓝 ν)) {U : Set X} (ho : IsOpen U)
    {c : ℝ≥0∞} (hb : ∀ᶠ T in atTop, flowEmpiricalMeasure q T U ≤ c) :
    (ν : Measure X) U ≤ c := by
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto h ho).trans
    (liminf_le_of_frequently_le ?_)
  apply Eventually.frequently
  filter_upwards [hb.filter_mono hl, (eventually_gt_atTop (0 : ℝ)).filter_mono hl] with T ht ht'
  rwa [toMeasure_flowEmpiricalProbability hq ht']

/-- A weak limit assigns zero mass to any set with open neighborhoods that
the trajectory visits for arbitrarily small fractions of time. -/
theorem measure_eq_zero_of_tendsto_flowEmpiricalProbability (hl : l ≤ atTop)
    (h : Tendsto (flowEmpiricalProbability q hq) l (𝓝 ν)) {S : Set X}
    (hS : ∀ ε : ℝ, 0 < ε → ∃ U : Set X, IsOpen U ∧ S ⊆ U ∧
      ∀ᶠ T in atTop, flowEmpiricalMeasure q T U ≤ ENNReal.ofReal ε) :
    (ν : Measure X) S = 0 := by
  by_contra! hne
  obtain ⟨r, _, hr, hr'⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_of_ne_zero hne)
  obtain ⟨U, ho, hsu, hb⟩ := hS r (ENNReal.ofReal_pos.mp hr)
  exact hr'.not_ge ((measure_mono hsu).trans
    (measure_le_of_tendsto_flowEmpiricalProbability hl h ho hb))

/-- Every weak limit is supported on the closure of the trajectory. -/
theorem support_subset_closure_range_of_tendsto_flowEmpiricalProbability (hl : l ≤ atTop)
    (h : Tendsto (flowEmpiricalProbability q hq) l (𝓝 ν)) :
    (ν : Measure X).support ⊆ closure (range q) := by
  apply Measure.support_subset_of_isClosed isClosed_closure
  apply nonpos_iff_eq_zero.mp
  apply measure_le_of_tendsto_flowEmpiricalProbability hl h isClosed_closure.isOpen_compl
  exact Eventually.of_forall fun T ↦ (flowEmpiricalMeasure_compl_eq_zero hq
    isClosed_closure.measurableSet subset_closure T).le

/-- Every continuous map that shifts time on a measurable trajectory preserves
each weak limit of the empirical probabilities. -/
theorem measurePreserving_of_tendsto_flowEmpiricalProbability {F : X → X} (hF : Continuous F)
    {s : ℝ} (he : ∀ t, F (q t) = q (t + s)) (hl : l ≤ atTop)
    (h : Tendsto (flowEmpiricalProbability q hq) l (𝓝 ν)) :
    MeasurePreserving F (ν : Measure X) (ν : Measure X) := by
  refine ⟨hF.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_⟩
  rw [integral_map hF.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hF h.mapClusterPt
    (g := f) ?_
  have hlim : Tendsto (fun T ↦ 2 * (‖f‖ * |s|) / T) l (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_id).mono_left hl
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(eventually_gt_atTop (0 : ℝ)).filter_mono hl] with T ht
  rw [toMeasure_flowEmpiricalProbability hq ht,
    integral_flowEmpiricalMeasure hq ht.le (f.continuous.measurable.comp hF.measurable),
    integral_flowEmpiricalMeasure hq ht.le f.continuous.measurable, ← dist_eq_norm]
  simp only [Function.comp_apply, he]
  exact dist_intervalAverage_add_le (q := fun t ↦ f (q t))
    (fun a b ↦ (intervalIntegrable_const (c := ‖f‖)).mono_fun'
      (f.continuous.measurable.comp hq).aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _))
    (fun _ ↦ f.norm_coe_le_norm _) ht s

end TauCeti
