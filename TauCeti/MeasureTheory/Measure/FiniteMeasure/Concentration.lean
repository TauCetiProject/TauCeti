/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Concentration at atoms of weak limits of finite measures

For a sequence of finite measures of bounded mass, the large atoms of a weak subsequential limit
identify the concentration points. On balls about those points, the measures eventually exceed
any smaller threshold. Off the concentration set, a sufficiently small closed ball has eventually
subthreshold mass.

A small-energy estimate turns this eventual small mass into a local uniform upper bound for
functions on varying source spaces mapped into the ambient space. Each function is assumed
bounded above separately: the small-energy estimate controls a tail and the individual bounds
control the finitely many earlier terms. The admissible radius may depend on the center.
The local estimates below combine with
`exists_strictMono_tendsto_and_finite_setOf_le_measure_singleton` to give uniform upper bounds
away from the large atoms of a weak subsequential limit.

## References

* O. Chodosh, *Introduction to minimal surfaces*, Theorem 31.3.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory.FiniteMeasure

/-- If the limiting singleton mass is below a threshold, some closed ball of positive radius
has eventually subthreshold mass along any weakly convergent family of finite measures. -/
theorem exists_eventually_measure_closedBall_lt_of_tendsto {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {L : Filter ι} {μs : ι → FiniteMeasure X}
    {ν : FiniteMeasure X} (h : Tendsto μs L (𝓝 ν)) {x : X} {ε : ℝ≥0∞}
    (hx : (ν : Measure X) {x} < ε) :
    ∃ r > 0, ∀ᶠ i in L, (μs i : Measure X) (closedBall x r) < ε := by
  obtain ⟨V, hxV, hVo, hV⟩ := ({x} : Set X).exists_isOpen_lt_of_lt _ hx
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds (hxV (mem_singleton x)))
  exact ⟨r, hr, eventually_lt_of_limsup_lt
    ((limsup_measure_closed_le_of_tendsto h isClosed_closedBall).trans_lt
      ((measure_mono hrV).trans_lt hV))⟩

/-- Every open ball eventually has mass above any threshold strictly below the limiting
singleton mass, along any weakly convergent family of finite measures. -/
theorem eventually_lt_measure_ball_of_lt_measure_singleton_of_tendsto {X ι : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {L : Filter ι}
    {μs : ι → FiniteMeasure X} {ν : FiniteMeasure X} (h : Tendsto μs L (𝓝 ν))
    {x : X} {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞} (hε : ε < (ν : Measure X) {x}) :
    ∀ᶠ i in L, ε < (μs i : Measure X) (ball x r) := by
  -- The closure is measurable even when the singleton is not.
  let χ := thickenedIndicator hr (closure ({x} : Set X))
  have hball (m : Measure X) : ∫⁻ y, (χ y : ℝ≥0∞) ∂m ≤ m (ball x r) := by
    rw [← lintegral_indicator_one measurableSet_ball]
    refine lintegral_mono fun y ↦ ?_
    by_cases hy : y ∈ ball x r
    · simpa only [indicator_of_mem hy, Pi.one_apply, ENNReal.coe_le_one_iff] using
        thickenedIndicator_le_one hr (closure {x}) y
    · rw [indicator_of_notMem hy, thickenedIndicator_zero hr (closure {x})
        (by rwa [thickening_closure, thickening_singleton])]
      simp
  have hlt : ε < ∫⁻ y, (χ y : ℝ≥0∞) ∂(ν : Measure X) :=
    hε.trans_le ((measure_mono subset_closure).trans
      (measure_le_lintegral_thickenedIndicator _ isClosed_closure.measurableSet hr))
  exact ((tendsto_iff_forall_lintegral_tendsto.1 h χ).eventually_const_lt hlt).mono
    fun i hi ↦ hi.trans_le (hball _)

/-- A sequence of finite measures of uniformly bounded mass on a compact metric space has a
weakly convergent subsequence. At each atom of the limit of mass at least `ε`, every open ball
eventually has mass above any strictly smaller threshold. Off those atoms there is a closed ball
of positive radius with eventually subthreshold mass. There are finitely many such atoms, and
their number multiplied by `ε` is at most `C`. -/
theorem exists_strictMono_tendsto_and_finite_setOf_le_measure_singleton {X : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → FiniteMeasure X) {C ε : ℝ≥0} (hC : ∀ i, (μ i).mass ≤ C) (hε : 0 < ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : FiniteMeasure X, Tendsto (μ ∘ φ) atTop (𝓝 ν) ∧
      {x | (ε : ℝ≥0∞) ≤ (ν : Measure X) {x}}.Finite ∧
      ({x | (ε : ℝ≥0∞) ≤ (ν : Measure X) {x}}.ncard : ℝ≥0∞) * ε ≤ C ∧
      (∀ x ∉ {x | (ε : ℝ≥0∞) ≤ (ν : Measure X) {x}},
        ∃ r > 0, ∀ᶠ i in atTop, (μ (φ i) : Measure X) (closedBall x r) < ε) ∧
      ∀ x ∈ {x | (ε : ℝ≥0∞) ≤ (ν : Measure X) {x}}, ∀ r > 0, ∀ ε' : ℝ≥0∞, ε' < ε →
        ∀ᶠ i in atTop, ε' < (μ (φ i) : Measure X) (ball x r) := by
  obtain ⟨ν, hν, φ, hφ, hlim⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X C).tendsto_subseq hC
  refine ⟨φ, hφ, ν, hlim,
    (ν : Measure X).finite_setOf_le_measure_singleton (by exact_mod_cast hε.ne'),
    ((ν : Measure X).ncard_setOf_le_measure_singleton_mul_le ε).trans ?_, ?_, ?_⟩
  · rw [← ennreal_mass]
    exact_mod_cast hν
  · intro x hx
    exact exists_eventually_measure_closedBall_lt_of_tendsto hlim (lt_of_not_ge hx)
  · intro x hx r hr ε' hε'
    exact eventually_lt_measure_ball_of_lt_measure_singleton_of_tendsto hlim hr (hε'.trans_le hx)

end MeasureTheory.FiniteMeasure

namespace TauCeti

/-- An eventual small-mass bound on a closed ball, together with a small-energy estimate for
positive radii up to `r₀` at its center, gives a local uniform upper bound. The functions may
have varying source spaces mapped into the ambient space by `f j`. Each `q j` is assumed
bounded above, with no common bound required; these individual bounds control the finite
prefix before the small-energy estimate applies. No finiteness or measurability of balls is
required. -/
theorem exists_pos_forall_le_of_eventually_measure_closedBall_lt
    {X : ℕ → Type*} {N : Type*} [PseudoMetricSpace N] [MeasurableSpace N]
    (μ : ℕ → MeasureTheory.Measure N) {f : ∀ j, X j → N} {q : ∀ j, X j → ℝ}
    (hq : ∀ j, BddAbove (range (q j))) {ε : ℝ≥0∞} {x : N} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreg : ∀ r > 0, r ≤ r₀ → ∃ A : ℝ, ∀ j,
      μ j (ball x r) < ε → ∀ y, f j y ∈ ball x (r / 2) → q j y ≤ A)
    {s : ℝ} (hs : 0 < s) (hsmall : ∀ᶠ j in atTop, μ j (closedBall x s) < ε) :
    ∃ r > 0, ∃ A : ℝ, ∀ j y, f j y ∈ ball x r → q j y ≤ A := by
  let r := min s r₀
  have hr : 0 < r := lt_min hs hr₀
  have hsub : ball x r ⊆ closedBall x s :=
    (ball_subset_ball (min_le_left _ _)).trans ball_subset_closedBall
  obtain ⟨A, hA⟩ := hreg r hr (min_le_right _ _)
  obtain ⟨n, hn⟩ := eventually_atTop.1 hsmall
  obtain ⟨B, hB⟩ : BddAbove (⋃ j ∈ Iio n, range (q j)) :=
    (finite_Iio n).bddAbove_biUnion.2 fun j _ ↦ hq j
  refine ⟨r / 2, half_pos hr, max A B, fun j y hy ↦ ?_⟩
  rcases lt_or_ge j n with hj | hj
  · exact (hB (mem_biUnion hj (mem_range_self y))).trans (le_max_right _ _)
  · exact (hA j ((MeasureTheory.measure_mono hsub).trans_lt (hn j hj)) y hy).trans
      (le_max_left _ _)

end TauCeti

namespace MeasureTheory.FiniteMeasure

/-- Along a weakly convergent sequence of finite measures, a small-energy estimate for positive
radii up to `r₀` at `x` gives a local uniform upper bound whenever the limiting singleton mass
at `x` is below `ε`. Each function `q j` is assumed bounded above separately, with no common
bound required, to control the finitely many terms before the small-energy estimate applies.
Combined with `exists_strictMono_tendsto_and_finite_setOf_le_measure_singleton`, this gives local
uniform upper bounds off the large atoms of a weak subsequential limit. -/
theorem exists_pos_forall_le_of_measure_singleton_lt_of_tendsto
    {X : ℕ → Type*} {N : Type*} [PseudoMetricSpace N] [MeasurableSpace N] [BorelSpace N]
    {μ : ℕ → FiniteMeasure N} {ν : FiniteMeasure N} (h : Tendsto μ atTop (𝓝 ν))
    {f : ∀ j, X j → N} {q : ∀ j, X j → ℝ} (hq : ∀ j, BddAbove (range (q j)))
    {ε : ℝ≥0∞} {x : N} (hx : (ν : Measure N) {x} < ε) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreg : ∀ r > 0, r ≤ r₀ → ∃ A : ℝ, ∀ j,
      (μ j : Measure N) (ball x r) < ε → ∀ y, f j y ∈ ball x (r / 2) → q j y ≤ A) :
    ∃ r > 0, ∃ A : ℝ, ∀ j y, f j y ∈ ball x r → q j y ≤ A := by
  obtain ⟨s, hs, hsmall⟩ := exists_eventually_measure_closedBall_lt_of_tendsto h hx
  exact TauCeti.exists_pos_forall_le_of_eventually_measure_closedBall_lt
    (fun j ↦ (μ j : Measure N)) hq hr₀ hreg hs hsmall

end MeasureTheory.FiniteMeasure
