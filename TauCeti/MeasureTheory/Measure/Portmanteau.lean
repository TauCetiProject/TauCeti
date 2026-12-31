/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Support

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Basic
import TauCeti.MeasureTheory.Measure.SmallPartition
import TauCeti.Topology.Instances.ENNReal

/-!
# Continuity sets, null-boundary thickenings and finite partitions

The portmanteau theorem makes the masses of a set converge along weak convergence as soon as the
limit law does not charge the boundary of the set. Mathlib's `exists_null_frontier_thickening`
supplies, for one set, thickening radii in any interval whose thickenings have null boundary. This
file chooses a single radius that works simultaneously for countably many sets. It then uses this
to cut a separable space into finitely many continuity sets of small diameter, apart from one set
of arbitrarily small probability.

Weak convergence of finite measures also implies convergence of their masses on sets with
null boundary, including when the limit measure is zero. This extends the probability-measure
portmanteau API and is useful when localizing locally finite measures. In the other direction, the
open-set half of the portmanteau theorem holds for finite measures along any filter, countably
generated or not: lower bounds on the masses of open sets and an upper bound on the total mass give
convergence of the integrals of bounded continuous functions.

## Main statements

* `MeasureTheory.FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto` — weak convergence
  of finite measures implies convergence on every continuity set of the limit measure.

* `MeasureTheory.Measure.tendsto_integral_of_forall_isOpen_le_liminf_of_limsup_measure_univ_le` —
  the open-set portmanteau criterion for a finite limit measure along any filter: lower bounds on
  open sets and an upper bound on the total mass give convergence of the integrals of bounded
  continuous functions; the measures need not be probability measures.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_forall_isOpen_le_liminf` — the open-set portmanteau
  criterion for probability measures along any filter.
* `MeasureTheory.Measure.lintegral_le_liminf_lintegral_of_forall_isOpen_le_liminf` — Fatou's lemma
  in the layer-cake form along any filter.
* `MeasureTheory.Measure.integral_eq_toReal_lintegral_add_norm_sub` — the integral of a bounded
  continuous function `f` against a finite measure, as a lower Lebesgue integral of `f + ‖f‖`.
* `MeasureTheory.Measure.exists_forall_null_frontier_thickening` — for countably many sets, some
  radius in any nonempty open interval gives thickenings whose boundaries are all null.
* `MeasureTheory.Measure.tendsto_measure_compl_biUnion_lt_eball` — a finite measure carried by the
  closure of the range of a sequence is exhausted by the balls of a fixed radius about its terms.
* `MeasureTheory.Measure.exists_partition_null_frontier_small_last` — a finite measure on a
  separable pseudometric space admits a finite measurable partition into null-boundary sets, all but
  the last lying in balls of a prescribed radius and the last having arbitrarily small measure.
* `MeasureTheory.Measure.tendsto_measure_nndist_ge_atTop` — the mass of the region at distance at
  least `n` from a basepoint tends to `0` for a finite measure.
* `MeasureTheory.ProbabilityMeasure.exists_eventually_measure_isClosed_le_of_tendsto` — if the
  masses under the limit law of a family of closed sets tend to `0`, then for every `ε > 0` one of
  these sets eventually has mass at most `ε` along a weakly convergent family.
* `MeasureTheory.ProbabilityMeasure.exists_measure_nndist_ge_le_of_tendsto` — along a weakly
  convergent family of probability measures, the mass outside some ball about a basepoint is
  eventually at most any prescribed `ε > 0`.
* `MeasureTheory.ProbabilityMeasure.lowerSemicontinuous_apply_of_isOpen` — the mass of an open set
  is a lower semicontinuous function of a probability measure in the weak topology.
* `MeasureTheory.ProbabilityMeasure.measureReal_le_of_mapClusterPt_of_isOpen`,
  `MeasureTheory.ProbabilityMeasure.le_measureReal_of_mapClusterPt_of_isClosed` — bounds for the
  masses of open and closed sets under a weak cluster point.
* `MeasureTheory.ProbabilityMeasure.eventually_measure_pos_of_tendsto_of_mem_support` — along a
  weakly convergent family of probability measures, every neighbourhood of a point of the support
  of the limit eventually has positive mass.
* `MeasureTheory.ProbabilityMeasure.measure_compl_eq_zero_of_tendsto` — if a weakly convergent
  family of probability measures is eventually carried by a closed set, so is its limit.
* `MeasureTheory.ProbabilityMeasure.ae_nonneg_of_tendsto` — the same for the set of nonnegative
  elements, stated with almost everywhere inequalities.
* `MeasureTheory.ProbabilityMeasure.tendsto_nhdsWithin_closure_of_eventually_compl_eq_zero` — weak
  convergence of probability measures eventually carried by `K` yields convergence within the
  closed set of probability measures carried by `closure K`.
* `MeasureTheory.ProbabilityMeasure.tendsto_of_forall_tendsto_integral_contDiff_hasCompactSupport`
  — on a finite-dimensional real normed space, smooth compactly supported test functions determine
  weak convergence of probability measures.
* `ProbabilityMeasure.tendsto_integral_sub_integral_of_forall_contDiff_hasCompactSupport` — on a
  real normed space, if the integrals of two families of probability measures against every smooth
  compactly supported function become asymptotically equal, so do their integrals against every
  continuous compactly supported function.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

namespace MeasureTheory.Measure

variable {Ω : Type*} [MeasurableSpace Ω] [PseudoEMetricSpace Ω] [OpensMeasurableSpace Ω]

/-- For countably many sets `s k` and an s-finite measure `μ`, some radius in any nonempty open
interval gives thickenings whose boundaries are all `μ`-null: for each set only countably many
radii fail, and a nonempty open interval of reals is uncountable. -/
theorem exists_forall_null_frontier_thickening (μ : Measure Ω) [SFinite μ] {ι : Type*}
    [Countable ι] (s : ι → Set Ω) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, ∀ k, μ (frontier (Metric.thickening r (s k))) = 0 := by
  have hcount (k : ι) : {r : ℝ | 0 < μ (frontier (Metric.thickening r (s k)))}.Countable :=
    countable_meas_pos_of_disjoint_iUnion (fun r ↦ isClosed_frontier.measurableSet)
      (Metric.frontier_thickening_disjoint (s k))
  obtain ⟨r, hr, hr'⟩ :
      (Ioo a b \ ⋃ k, {r : ℝ | 0 < μ (frontier (Metric.thickening r (s k)))}).Nonempty := by
    refine nonempty_of_not_subset fun hsub ↦ ?_
    exact (Cardinal.Real.Ioo_countable_iff.1 ((countable_iUnion hcount).mono hsub)).not_gt hab
  refine ⟨r, hr, fun k ↦ ?_⟩
  by_contra hk
  exact hr' (mem_iUnion.2 ⟨k, pos_iff_ne_zero.2 hk⟩)

/-- If almost every point for a finite measure `μ` lies in the closure of the range of a sequence
`u`, then for every radius `ρ > 0` the complement of the union of the first `N` balls of radius `ρ`
around the points `u k` has measure tending to `0` as `N → ∞`. -/
theorem tendsto_measure_compl_biUnion_lt_eball (μ : Measure Ω) [IsFiniteMeasure μ] {u : ℕ → Ω}
    (hu : ∀ᵐ x ∂μ, x ∈ closure (range u)) {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    Tendsto (fun N ↦ μ (⋃ k < N, Metric.eball (u k) ρ)ᶜ) atTop (𝓝 0) := by
  have hlim := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun N ↦ (⋃ k < N, Metric.eball (u k) ρ)ᶜ)
    (fun N ↦ (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      Metric.isOpen_eball.measurableSet).compl.nullMeasurableSet)
    (fun M N hMN ↦ compl_subset_compl.2 <| iUnion_mono fun _ ↦
      iUnion_subset_iUnion_const fun hk ↦ lt_of_lt_of_le hk hMN) ⟨0, measure_ne_top _ _⟩
  have hnull : μ (⋂ N, (⋃ k < N, Metric.eball (u k) ρ)ᶜ) = 0 := by
    refine measure_mono_null (t := (closure (range u))ᶜ) (fun x hx hxu ↦ ?_) hu
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := EMetric.mem_closure_iff.1 hxu ρ hρ
    exact mem_iInter.1 hx (k + 1) (mem_iUnion₂.2 ⟨k, k.lt_succ_self, hk⟩)
  simpa only [Function.comp_def, hnull] using hlim

/-- For a dense sequence `u` and a radius `ρ > 0`, the complement of the union of the first `N`
balls of radius `ρ` around the points `u k` has measure tending to `0` as `N → ∞`. -/
theorem tendsto_measure_compl_biUnion_lt_ball {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {u : ℕ → X} (hu : DenseRange u)
    {ρ : ℝ} (hρ0 : 0 < ρ) :
    Tendsto (fun N ↦ μ (⋃ k < N, Metric.ball (u k) ρ)ᶜ) atTop (𝓝 0) := by
  simpa only [Metric.eball_ofReal] using
    tendsto_measure_compl_biUnion_lt_eball μ (.of_forall hu) (ENNReal.ofReal_pos.2 hρ0)

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace.SeparableSpace X]

/-- A finite partition of `X` into pieces of `μ`-null boundary: all but the last piece lie in
balls of radius `r`, and the last piece has `μ`-mass at most `ε`. -/
theorem exists_partition_null_frontier_small_last (μ : Measure X) [IsFiniteMeasure μ] {r : ℝ}
    (hr : 0 < r) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (N : ℕ) (A : Fin (N + 1) → Set X), (∀ i, MeasurableSet (A i)) ∧
      Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ ∧ (∀ i, μ (frontier (A i)) = 0) ∧
      (∀ i : Fin (N + 1), i ≠ Fin.last N → ∃ x, A i ⊆ Metric.ball x r) ∧
      μ (A (Fin.last N)) ≤ ε := by
  -- On the empty space the single cell `univ` is null.
  cases isEmpty_or_nonempty X
  · refine ⟨0, fun _ ↦ univ, fun _ ↦ .univ,
      fun i j hij ↦ (hij (Subsingleton.elim (α := Fin 1) i j)).elim, iUnion_const _,
      fun _ ↦ by simp, fun i hi ↦ (hi (Subsingleton.elim (α := Fin 1) _ _)).elim, ?_⟩
    simp [univ_eq_empty_iff.2 ‹IsEmpty X›]
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨ρ, ⟨hρ0, hρr⟩, hρ⟩ := μ.exists_forall_null_frontier_thickening (fun k ↦ {u k}) hr
  simp only [Metric.thickening_singleton] at hρ
  -- The union of the first `N` balls exhausts the space, so its complement becomes small.
  set G : ℕ → Set X := fun N ↦ ⋃ k < N, Metric.ball (u k) ρ
  have hG : Tendsto (fun N ↦ μ (G N)ᶜ) atTop (𝓝 0) :=
    tendsto_measure_compl_biUnion_lt_ball μ hu hρ0
  obtain ⟨N, hN⟩ := (hG.eventually (ge_mem_nhds hε)).exists
  -- The cells: the first `N` balls made disjoint, followed by the rest of the space.
  set f : Fin (N + 1) → Set X := fun i ↦
    if (i : ℕ) < N then Metric.ball (u i) ρ else univ with hf
  have hfm (i : Fin (N + 1)) : MeasurableSet (f i) := by
    simp only [hf]
    split_ifs
    exacts [measurableSet_ball, MeasurableSet.univ]
  have hff (i : Fin (N + 1)) : μ (frontier (f i)) = 0 := by
    simp only [hf]
    split_ifs
    exacts [hρ _, by simp]
  refine ⟨N, disjointed f, fun i ↦ disjointedRec (p := MeasurableSet)
    (fun t j ht ↦ ht.diff (hfm j)) (hfm i), disjoint_disjointed f, ?_, fun i ↦ ?_, fun i hi ↦ ?_,
    ?_⟩
  · rw [iUnion_disjointed, eq_univ_iff_forall]
    exact fun x ↦ mem_iUnion.2 ⟨Fin.last N, by simp [hf]⟩
  · exact TauCeti.null_frontier_disjointed hff i
  · have hiN : (i : ℕ) < N := by simpa using Fin.val_lt_last hi
    refine ⟨u i, (disjointed_subset f i).trans ?_⟩
    simp only [hf, hiN, ite_true]
    exact Metric.ball_subset_ball hρr.le
  · refine le_trans (measure_mono fun x hx ↦ ?_) hN
    rw [disjointed_eq_inter_compl] at hx
    simp only [mem_inter_iff, mem_iInter, mem_compl_iff] at hx
    simp only [G, mem_compl_iff, mem_iUnion, not_exists]
    intro k hk hxk
    refine hx.2 ⟨k, by omega⟩ (Fin.mk_lt_of_lt_val (by simpa using hk)) ?_
    simp [hf, hk, hxk]

end MeasureTheory.Measure

namespace MeasureTheory.FiniteMeasure

variable {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [HasOuterApproxClosed X] {l : Filter ι}
  {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}

/-- Weak convergence of finite measures gives convergence on every continuity set of the
limit measure. No measurability assumption on the set is needed. -/
theorem tendsto_measure_of_null_frontier_of_tendsto
    (h : Tendsto μs l (𝓝 μ)) {s : Set X} (hs : (μ : Measure X) (frontier s) = 0) :
    Tendsto (fun i ↦ (μs i : Measure X) s) l (𝓝 ((μ : Measure X) s)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simpa only [Set.eq_empty_of_isEmpty s, measure_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ≥0∞)) l (𝓝 0))
  by_cases hμ : μ = 0
  · subst μ
    simp only [toMeasure_zero, FunLike.coe_zero, Pi.zero_apply]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [Function.comp_def, ennreal_mass, zero_mass, ENNReal.coe_zero] using
        (ENNReal.continuous_coe.tendsto _).comp h.mass)
      (fun _ ↦ bot_le) (fun _ ↦ measure_mono (subset_univ s))
  · have hn := tendsto_normalize_of_tendsto h hμ
    have hboundary : (μ.normalize : Measure X) (frontier s) = 0 := by
      simp [toMeasure_normalize_eq_of_ne_zero μ hμ, hs]
    have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto hn
      (by simpa only [ProbabilityMeasure.null_iff_toMeasure_null] using hboundary)
    have hprod := h.mass.mul hp
    simp_rw [← self_eq_mass_mul_normalize] at hprod
    simpa only [Function.comp_def, ennreal_coeFn_eq_coeFn_toMeasure] using
      (ENNReal.continuous_coe.tendsto _).comp hprod

end MeasureTheory.FiniteMeasure

namespace MeasureTheory.Measure

open scoped BoundedContinuousFunction

section OpenLowerBound

variable {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  {l : Filter ι} {μs : ι → Measure X} {μ : Measure X}

/-- The staircase function with steps of height `h` at the levels `h, 2 h, …, N h` lies between
`min r ((N + 1) h) - h` and `min r (N h)`, up to taking positive parts. -/
private theorem ofReal_min_sub_le_sum_and_sum_le (h r : ℝ) (N : ℕ) :
    ENNReal.ofReal (min r ((N + 1) * h) - h) ≤
        ∑ k ∈ Finset.range N, (Ioi ((k + 1) * h)).indicator (fun _ ↦ ENNReal.ofReal h) r ∧
      ∑ k ∈ Finset.range N, (Ioi ((k + 1) * h)).indicator (fun _ ↦ ENNReal.ofReal h) r ≤
        ENNReal.ofReal (min r (N * h)) := by
  rcases le_or_gt h 0 with hh | hh
  · have h0 : min r ((N + 1) * h) - h ≤ 0 := by
      linarith [min_le_right r ((N + 1) * h), mul_nonpos_of_nonneg_of_nonpos N.cast_nonneg hh]
    simp [ENNReal.ofReal_of_nonpos hh, ENNReal.ofReal_of_nonpos h0]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    push_cast
    by_cases hr : (N + 1) * h < r
    · have hN : 0 ≤ N * h := by positivity
      rw [min_eq_right hr.le, min_eq_right (by linarith), add_one_mul, add_sub_cancel_right] at ih
      rw [indicator_of_mem (mem_Ioi.2 hr), min_eq_right hr.le, le_antisymm ih.2 ih.1,
        ← ENNReal.ofReal_add hN hh.le]
      exact ⟨ENNReal.ofReal_le_ofReal (by linarith [min_le_right r ((N + 1 + 1) * h)]),
        ENNReal.ofReal_le_ofReal (by linarith)⟩
    · rw [indicator_of_notMem (by simpa using hr), add_zero, min_eq_left (not_lt.1 hr)]
      rw [min_eq_left (not_lt.1 hr)] at ih
      exact ⟨(ENNReal.ofReal_le_ofReal (by gcongr; exact min_le_left _ _)).trans ih.1,
        ih.2.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))⟩

/-- **Fatou's lemma for the portmanteau criterion, along any filter.** If
`μ G ≤ liminf μs i G` for every open set `G`, then the same lower bound holds for the integrals of
the positive part of every continuous real function. -/
theorem lintegral_le_liminf_lintegral_of_forall_isOpen_le_liminf
    (h_open : ∀ G, IsOpen G → μ G ≤ liminf (fun i ↦ μs i G) l) {f : X → ℝ}
    (hf : Continuous f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂μs i) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  -- Approximate `f⁺` from below by the staircases with `n * n` steps of height `1 / (n + 1)`.
  let h (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let s (n : ℕ) (x : X) : ℝ≥0∞ := ∑ k ∈ Finset.range (n * n),
    (f ⁻¹' Ioi ((k + 1) * h n)).indicator (fun _ ↦ ENNReal.ofReal (h n)) x
  have hG (n k : ℕ) : IsOpen (f ⁻¹' Ioi ((k + 1) * h n)) := isOpen_Ioi.preimage hf
  have hs (n : ℕ) (ν : Measure X) : ∫⁻ x, s n x ∂ν =
      ∑ k ∈ Finset.range (n * n), ENNReal.ofReal (h n) * ν (f ⁻¹' Ioi ((k + 1) * h n)) := by
    rw [lintegral_finsetSum _ fun k _ ↦ measurable_const.indicator (hG n k).measurableSet]
    exact Finset.sum_congr rfl fun k _ ↦ lintegral_indicator_const (hG n k).measurableSet _
  have hlim (x : X) : ENNReal.ofReal (f x) ≤ liminf (fun n ↦ s n x) atTop := by
    have h0 : Tendsto (fun n ↦ ENNReal.ofReal (f x - h n)) atTop (𝓝 (ENNReal.ofReal (f x))) := by
      simpa [h] using ENNReal.tendsto_ofReal
        (tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
    rw [← h0.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (f x + 1)] with n hn
    refine le_of_eq_of_le ?_ (ofReal_min_sub_le_sum_and_sum_le (h n) (f x) (n * n)).1
    rw [min_eq_left]
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ
      ≤ ∫⁻ x, liminf (fun n ↦ s n x) atTop ∂μ := lintegral_mono hlim
    _ ≤ liminf (fun n ↦ ∫⁻ x, s n x ∂μ) atTop := lintegral_liminf_le fun n ↦
        Finset.measurable_fun_sum _ fun k _ ↦ measurable_const.indicator (hG n k).measurableSet
    _ ≤ liminf (fun i ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂μs i) l := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
        obtain ⟨n, hn⟩ := hb.exists
        rw [hs] at hn
        -- The integral of a staircase is a finite sum of masses of open sets.
        refine (hn.trans (Finset.sum_le_sum fun k _ ↦
          mul_le_mul_right (h_open _ (hG n k)) _)).trans ?_
        simp_rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
        refine (ENNReal.sum_liminf_le_liminf_sum _ _).trans
          (liminf_le_liminf <| .of_forall fun i ↦ ?_)
        rw [← hs]
        exact lintegral_mono fun x ↦ (ofReal_min_sub_le_sum_and_sum_le (h n) (f x) _).2.trans
          (ENNReal.ofReal_le_ofReal (min_le_left _ _))

/-- For a finite measure, the integral of a bounded continuous function `f` is the integral of the
nonnegative function `f + ‖f‖`, computed as a lower Lebesgue integral, minus `‖f‖` times the total
mass. -/
theorem integral_eq_toReal_lintegral_add_norm_sub (ν : Measure X) [IsFiniteMeasure ν]
    (f : X →ᵇ ℝ) :
    ∫ x, f x ∂ν = (∫⁻ x, ENNReal.ofReal (f x + ‖f‖) ∂ν).toReal - ‖f‖ * ν.real univ := by
  have hnn : ∀ x, 0 ≤ f x + ‖f‖ := f.add_norm_nonneg
  rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
      (f.continuous.add continuous_const).aestronglyMeasurable,
    integral_add (f.integrable ν) (integrable_const _), integral_const, smul_eq_mul, mul_comm,
    add_sub_cancel_right]

/-- **The open-set portmanteau criterion for finite measures.** Let `μ` be a finite measure and
let `μs i` be measures along any filter. If `μ G ≤ liminf μs i G` for every open set `G` and
`limsup μs i univ ≤ μ univ`, then `∫ f ∂μs i → ∫ f ∂μ` for every bounded continuous real function
`f`. For probability measures this is
`MeasureTheory.ProbabilityMeasure.tendsto_of_forall_isOpen_le_liminf`; here the total masses need
not be fixed in advance. -/
theorem tendsto_integral_of_forall_isOpen_le_liminf_of_limsup_measure_univ_le
    [IsFiniteMeasure μ] (h_open : ∀ G, IsOpen G → μ G ≤ liminf (fun i ↦ μs i G) l)
    (h_univ : limsup (fun i ↦ μs i univ) l ≤ μ univ) (f : X →ᵇ ℝ) :
    Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := by
  set C := ‖f‖
  -- The total masses converge, and are eventually finite.
  have hmass : Tendsto (fun i ↦ μs i univ) l (𝓝 (μ univ)) :=
    tendsto_of_le_liminf_of_limsup_le (h_open univ isOpen_univ) h_univ
  have hfin : ∀ᶠ i in l, μs i univ < (∞ : ℝ≥0∞) := hmass.eventually_lt_const (measure_lt_top μ univ)
  -- Split the constant `2 C` as `(f + C) + (C - f)`, two nonnegative continuous functions whose
  -- integrals satisfy the lower bound, and whose sum has converging integrals.
  have h₁ : 0 ≤ fun x ↦ f x + C := f.add_norm_nonneg
  have h₂ : 0 ≤ fun x ↦ C - f x := f.norm_sub_nonneg
  have hm : Measurable fun x ↦ ENNReal.ofReal (f x + C) :=
    (f.continuous.add continuous_const).measurable.ennreal_ofReal
  have hsum (ν : Measure X) : ∫⁻ x, ENNReal.ofReal (f x + C) ∂ν +
      ∫⁻ x, ENNReal.ofReal (C - f x) ∂ν = ENNReal.ofReal (2 * C) * ν univ := by
    rw [← lintegral_add_left hm, ← lintegral_const]
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.ofReal_add (h₁ x) (h₂ x)]
    ring_nf
  have ha := ENNReal.tendsto_of_le_liminf_of_le_liminf_of_add_eq (fun i ↦ hsum (μs i))
    (by rw [hsum μ]; exact ENNReal.Tendsto.const_mul hmass (.inr ENNReal.ofReal_ne_top))
    (by rw [hsum μ]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ))
    (lintegral_le_liminf_lintegral_of_forall_isOpen_le_liminf h_open
      (f.continuous.add continuous_const))
    (lintegral_le_liminf_lintegral_of_forall_isOpen_le_liminf h_open
      (continuous_const.sub f.continuous))
  have hfinμ : (∫⁻ x, ENNReal.ofReal (f x + C) ∂μ) ≠ (∞ : ℝ≥0∞) := by
    refine ne_top_of_le_ne_top ?_ (le_self_add (b := ∫⁻ x, ENNReal.ofReal (C - f x) ∂μ))
    rw [hsum μ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ univ)
  rw [integral_eq_toReal_lintegral_add_norm_sub μ f]
  refine (((ENNReal.tendsto_toReal hfinμ).comp ha).sub
    (((ENNReal.tendsto_toReal (measure_ne_top μ univ)).comp hmass).const_mul C)).congr' ?_
  filter_upwards [hfin] with i hi
  have : IsFiniteMeasure (μs i) := ⟨hi⟩
  rw [integral_eq_toReal_lintegral_add_norm_sub (μs i) f, measureReal_def, Function.comp_apply,
    Function.comp_apply]

/-- **The open-set portmanteau criterion for probability measures, along any filter.** If
`μ G ≤ liminf μs i G` for every open set `G`, then `μs i → μ` weakly. Mathlib's
`MeasureTheory.tendsto_of_forall_isOpen_le_liminf'` is the case of a countably generated filter. -/
theorem _root_.MeasureTheory.ProbabilityMeasure.tendsto_of_forall_isOpen_le_liminf
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (h_open : ∀ G, IsOpen G → (μ : Measure X) G ≤ liminf (fun i ↦ (μs i : Measure X) G) l) :
    Tendsto μs l (𝓝 μ) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2
    (tendsto_integral_of_forall_isOpen_le_liminf_of_limsup_measure_univ_le h_open
      (limsup_le_of_le (by isBoundedDefault) (.of_forall fun _ ↦ by simp)))

end OpenLowerBound

end MeasureTheory.Measure

namespace MeasureTheory.Measure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- The mass of the closed region at distance at least `n` from a basepoint tends to `0` as `n`
tends to infinity. -/
theorem tendsto_measure_nndist_ge_atTop (μ : Measure X) [IsFiniteMeasure μ] (x : X) :
    Tendsto (fun n : ℕ ↦ μ {y | (n : ℝ≥0) ≤ nnDist x y}) atTop (𝓝 0) := by
  have := tendsto_measure_iInter_atTop (μ := μ)
    (s := fun n : ℕ ↦ {y | (n : ℝ≥0) ≤ nnDist x y})
    (fun n ↦ (isClosed_le continuous_const
      (continuous_const.nnDist continuous_id)).measurableSet.nullMeasurableSet)
    (fun m n hmn y hy ↦ (Nat.cast_le.2 hmn).trans hy) ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ n : ℕ, {y | (n : ℝ≥0) ≤ nnDist x y}) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun y hy ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (nnDist x y)
    exact (not_le.2 hn) (mem_iInter.1 hy n)
  simpa [hempty, Function.comp_def] using this

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

/-- **Closed sets of small mass for a weakly convergent family.** Let `F k` be closed sets whose
masses under the limit law tend to `0` along a nontrivial filter. Along a weakly convergent family
of probability measures, for every `ε > 0` there is `k` such that eventually the mass of `F k` is at
most `ε`. -/
theorem exists_eventually_measure_isClosed_le_of_tendsto {X : Type*} [TopologicalSpace X]
    [HasOuterApproxClosed X] [MeasurableSpace X] [OpensMeasurableSpace X] {γ κ : Type*}
    {L : Filter γ} {m : Filter κ} [m.NeBot] {μs : γ → ProbabilityMeasure X}
    {μ : ProbabilityMeasure X} (h : Tendsto μs L (𝓝 μ)) {F : κ → Set X} (hF : ∀ k, IsClosed (F k))
    (hμ : Tendsto (fun k ↦ (μ : Measure X) (F k)) m (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ k, ∀ᶠ i in L, (μs i : Measure X) (F k) ≤ ε := by
  obtain ⟨k, hk⟩ := (hμ.eventually_lt_const hε).exists
  exact ⟨k, (eventually_lt_of_limsup_lt
    ((limsup_measure_closed_le_of_tendsto h (hF k)).trans_lt hk)).mono fun _ hi ↦ hi.le⟩

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {γ : Type*} {L : Filter γ} {μs : γ → ProbabilityMeasure X} {μ : ProbabilityMeasure X}

/-- **Mass outside a large ball for a weakly convergent family.** Along a weakly convergent family
of probability measures, for every `ε > 0` there is a radius `R` such that eventually the mass
outside the ball of radius `R` about a basepoint is at most `ε`. -/
theorem exists_measure_nndist_ge_le_of_tendsto (h : Tendsto μs L (𝓝 μ)) (x : X) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ R : ℝ≥0, ∀ᶠ i in L, (μs i : Measure X) {y | R ≤ nnDist x y} ≤ ε := by
  obtain ⟨n, hn⟩ := exists_eventually_measure_isClosed_le_of_tendsto h
    (fun n : ℕ ↦ isClosed_le continuous_const (continuous_const.nnDist continuous_id))
    (Measure.tendsto_measure_nndist_ge_atTop (μ : Measure X) x) hε
  exact ⟨n, hn⟩

/-- Smooth compactly supported test functions determine weak convergence of probability measures
on a finite-dimensional real normed space. -/
theorem tendsto_of_forall_tendsto_integral_contDiff_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure E)) l (𝓝 (∫ x, f x ∂(μ : Measure E)))) :
    Tendsto μs l (𝓝 μ) := by
  rcases eq_or_neBot l with rfl | hl
  · simp
  apply tendsto_of_forall_isOpen_le_liminf'
  intro U hU
  rw [hU.measure_eq_iSup_isCompact (μ : Measure E)]
  refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
  obtain ⟨f, hf, h01, h1, hc, hsub⟩ := hK.exists_contDiff_cutoff hU hKU
  have htest := ENNReal.tendsto_ofReal (h f hf hc)
  have hl : ENNReal.ofReal (∫ x, f x ∂(μ : Measure E)) =
      l.liminf (fun i ↦ ENNReal.ofReal (∫ x, f x ∂(μs i : Measure E))) :=
    htest.liminf_eq.symm
  calc
    (μ : Measure E) K ≤ ENNReal.ofReal (∫ x, f x ∂(μ : Measure E)) :=
      (hf.continuous.integrable_of_hasCompactSupport hc).measure_le_integral
        (ae_of_all _ fun x ↦ (h01 (mem_range_self x)).1) fun x hx ↦ by
          have hfx : f x = 1 := interior_subset (h1 hx)
          exact hfx.ge
    _ = _ := hl
    _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun i ↦
      integral_le_measure (fun x _ ↦ (h01 (mem_range_self x)).2) fun x hx ↦
        (Function.notMem_support.mp (fun hs ↦ hx (hsub (subset_tsupport f hs)))).le)

/-- Smooth compactly supported test functions control vague convergence of differences: if the
integrals of `μs i` and `νs i` against every smooth compactly supported function become
asymptotically equal, then so do their integrals against every continuous compactly supported
function. No tightness is needed. -/
theorem tendsto_integral_sub_integral_of_forall_contDiff_hasCompactSupport
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {ι : Type*} {l : Filter ι}
    {μs νs : ι → ProbabilityMeasure E}
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure E) - ∫ x, f x ∂(νs i : Measure E)) l (𝓝 0))
    {f : E → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure E) - ∫ x, f x ∂(νs i : Measure E)) l (𝓝 0) := by
  -- On an infinite-dimensional space a continuous compactly supported function vanishes.
  rcases hc.eq_zero_or_finiteDimensional ℝ hf with rfl | hE
  · simpa using tendsto_const_nhds
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- A smooth compactly supported `g` with `|g - f| < ε / 4` everywhere.
  obtain ⟨u, K, hK, -, hu, hlim⟩ :=
    (contDiff_zero.2 hf).exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv hc
      isOpen_univ (subset_univ _)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 (hlim 0 le_rfl) (ε / 4) (by positivity)).exists
  let g := u n
  have hg : ContDiff ℝ ∞ g := (hu n).1
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport _) (hu n).2
  have hgf (x : E) : dist (g x) (f x) < ε / 4 := by
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, LinearIsometryEquiv.dist_map,
      dist_comm (f x)] using hn x
  have hclose (σ : ProbabilityMeasure E) :
      |∫ x, f x ∂(σ : Measure E) - ∫ x, g x ∂(σ : Measure E)| ≤ ε / 4 := by
    rw [← integral_sub (hf.integrable_of_hasCompactSupport hc)
      (hg.continuous.integrable_of_hasCompactSupport hgc), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε / 4) (.of_forall fun x ↦ ?_)).trans ?_
    · rw [← dist_eq_norm, dist_comm]
      exact (hgf x).le
    · simp
  filter_upwards [Metric.tendsto_nhds.1 (h g hg hgc) (ε / 4) (by positivity)] with i hi
  rw [Real.dist_eq, sub_zero] at hi ⊢
  calc |∫ x, f x ∂(μs i : Measure E) - ∫ x, f x ∂(νs i : Measure E)|
      = |(∫ x, g x ∂(μs i : Measure E) - ∫ x, g x ∂(νs i : Measure E)) +
          (∫ x, f x ∂(μs i : Measure E) - ∫ x, g x ∂(μs i : Measure E)) -
          (∫ x, f x ∂(νs i : Measure E) - ∫ x, g x ∂(νs i : Measure E))| := by
        congr 1
        ring
    _ ≤ ε / 4 + ε / 4 + ε / 4 := (abs_sub _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add hi.le (hclose _))) (hclose _))
    _ < ε := by linarith

section Support

variable {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [HasOuterApproxClosed Ω] {L : Filter ι} {μs : ι → ProbabilityMeasure Ω}
  {μ : ProbabilityMeasure Ω}

/-- The mass of an open set is a lower semicontinuous function of a probability measure in the
topology of weak convergence: this is the open-set half of the portmanteau theorem. In particular
the probability measures giving positive mass to an open set form an open set. -/
theorem lowerSemicontinuous_apply_of_isOpen {G : Set Ω} (hG : IsOpen G) :
    LowerSemicontinuous fun ν : ProbabilityMeasure Ω ↦ (ν : Measure Ω) G :=
  lowerSemicontinuous_iff_le_liminf.2 fun _ ↦ le_liminf_measure_open_of_tendsto tendsto_id hG

/-- If the masses of an open set are eventually at most `q` along a family of probability measures,
then so is its mass under every weak cluster point. -/
theorem measureReal_le_of_mapClusterPt_of_isOpen {F : Filter ι} (h : MapClusterPt μ F μs)
    {G : Set Ω} (hG : IsOpen G) {q : ℝ} (hq : ∀ᶠ i in F, (μs i : Measure Ω).real G ≤ q) :
    (μ : Measure Ω).real G ≤ q := by
  by_contra! hlt
  have hq₀ : 0 ≤ q :=
    let ⟨_, hi⟩ := (h.frequently Filter.univ_mem |>.and_eventually hq).exists
    measureReal_nonneg.trans hi.2
  have hG' : ENNReal.ofReal q < (μ : Measure Ω) G :=
    (ENNReal.ofReal_lt_iff_lt_toReal hq₀ (measure_ne_top _ _)).2 hlt
  obtain ⟨i, hi, hi'⟩ := ((h.frequently
    (lowerSemicontinuous_apply_of_isOpen hG μ _ hG')).and_eventually hq).exists
  exact hi'.not_gt ((ENNReal.ofReal_lt_iff_lt_toReal hq₀ (measure_ne_top _ _)).1 hi)

/-- If the masses of a closed set are eventually at least `q` along a family of probability
measures, then so is its mass under every weak cluster point. -/
theorem le_measureReal_of_mapClusterPt_of_isClosed {F : Filter ι} (h : MapClusterPt μ F μs)
    {C : Set Ω} (hC : IsClosed C) {q : ℝ} (hq : ∀ᶠ i in F, q ≤ (μs i : Measure Ω).real C) :
    q ≤ (μ : Measure Ω).real C := by
  have h' := measureReal_le_of_mapClusterPt_of_isOpen h hC.isOpen_compl (q := 1 - q)
    (hq.mono fun i hi ↦ by rw [probReal_compl_eq_one_sub hC.measurableSet]; linarith)
  rw [probReal_compl_eq_one_sub hC.measurableSet] at h'
  linarith

/-- Along a weakly convergent family of probability measures, every neighbourhood of a point of
the support of the limit eventually has positive mass. -/
theorem eventually_measure_pos_of_tendsto_of_mem_support (h : Tendsto μs L (𝓝 μ)) {x : Ω}
    (hx : x ∈ (μ : Measure Ω).support) {U : Set Ω} (hU : U ∈ 𝓝 x) :
    ∀ᶠ i in L, 0 < (μs i : Measure Ω) U := by
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  have hpos := (Measure.mem_support_iff_forall x).1 hx V (hV.mem_nhds hxV)
  filter_upwards [eventually_lt_of_lt_liminf
    (hpos.trans_le (le_liminf_measure_open_of_tendsto h hV))] with i hi
  exact hi.trans_le (measure_mono hVU)

/-- If a weakly convergent filter of probability measures is eventually carried by a closed set `K`,
then the limit measure is also carried by `K`. -/
theorem measure_compl_eq_zero_of_tendsto [L.NeBot] {K : Set Ω} (hK : IsClosed K)
    (hμs : ∀ᶠ i in L, (μs i : Measure Ω) Kᶜ = 0) (hlim : Tendsto μs L (𝓝 μ)) :
    (μ : Measure Ω) Kᶜ = 0 :=
  FiniteMeasure.measure_compl_eq_zero_of_tendsto (μs := fun i ↦ (μs i).toFiniteMeasure)
    (μ := μ.toFiniteMeasure) hK hμs ((tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds L).1 hlim)

/-- If a weakly convergent filter of probability measures is eventually carried by the nonnegative
elements, then so is the limit measure. -/
theorem ae_nonneg_of_tendsto [L.NeBot] [Zero Ω] [Preorder Ω] [ClosedIciTopology Ω]
    (hμs : ∀ᶠ i in L, ∀ᵐ x ∂(μs i : Measure Ω), 0 ≤ x) (hlim : Tendsto μs L (𝓝 μ)) :
    ∀ᵐ x ∂(μ : Measure Ω), 0 ≤ x := by
  simp only [← mem_Ici, eventually_mem_set, mem_ae_iff] at hμs ⊢
  exact measure_compl_eq_zero_of_tendsto isClosed_Ici hμs hlim

/-- Weak convergence of probability measures eventually carried by `K` yields convergence within
the closed set of probability measures carried by `closure K`. -/
theorem tendsto_nhdsWithin_closure_of_eventually_compl_eq_zero [L.NeBot] {K : Set Ω}
    (hμs : ∀ᶠ i in L, (μs i : Measure Ω) Kᶜ = 0) (hlim : Tendsto μs L (𝓝 μ)) :
    (μ : Measure Ω) (closure K)ᶜ = 0 ∧
      Tendsto μs L (𝓝[{ν : ProbabilityMeasure Ω | (ν : Measure Ω) (closure K)ᶜ = 0}] μ) := by
  have hμs_cl : ∀ᶠ i in L, (μs i : Measure Ω) (closure K)ᶜ = 0 :=
    hμs.mono fun i hi ↦ measure_mono_null (compl_subset_compl.mpr subset_closure) hi
  exact ⟨measure_compl_eq_zero_of_tendsto isClosed_closure hμs_cl hlim,
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim hμs_cl⟩

end Support

end MeasureTheory.ProbabilityMeasure
