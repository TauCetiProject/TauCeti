/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Arrival
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.CutSum
public import TauCeti.Probability.Distributions.Gumbel.Basic
import TauCeti.Analysis.SpecificLimits.Log.Threshold
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Approximation.Poisson.IsolatedCount
import TauCeti.Probability.Cdf
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Threshold

/-!
# The threshold for connectivity of the binomial random graph

The binomial random graph `G(V, p)` on `n` vertices becomes connected when `n p` passes `log n`,
and the transition happens in a window of bounded width: if `n → ∞` and `n p - log n → c`, then
`G(V, p)` is connected with probability tending to `exp (-e^(-c))`. Below the window, where
`n p - log n → -∞`, the probability tends to `0`, and above it, where `n p - log n → ∞`, to `1`.
This is the theorem of Erdős and Rényi, for independent edges.

A connected graph on at least two vertices has no isolated vertex. The converse fails only if two
components contain edges, which has probability at most `TauCeti.RandomGraph.cutSum n p`. That sum
tends to `0` already for `n p ≥ a log n` with `a > 1 / 2`. So in the window connectivity has the
same limiting probability as the absence of isolated vertices, whose number is asymptotically
Poisson with mean `e^(-c)`.

In the edge-clock process of `TauCeti.RandomGraph.clocks`, let `T` be the time at which the graph
becomes connected. The three regimes say that `n T - log n` converges in distribution to the
standard Gumbel law, whose distribution function is `exp (-e^(-x))`.

## Main results

* `SimpleGraph.binomialRandom_real_setOf_forall_not_isIsolated_sub_connected_le`: the probability
  of no isolated vertex exceeds that of connectivity by at most the cut sum.
* `SimpleGraph.tendsto_binomialRandom_real_setOf_connected`: the probability of connectivity in
  the window.
* `SimpleGraph.tendsto_binomialRandom_real_setOf_connected_nhds_zero` and
  `SimpleGraph.tendsto_binomialRandom_real_setOf_connected_nhds_one`: below and above the window.
* `TauCeti.RandomGraph.tendsto_clocks_real_setOf_mul_arrival_connected_sub_log_le` and
  `TauCeti.RandomGraph.tendstoInDistribution_mul_arrival_connected_sub_log`: the Gumbel limit of
  the time at which the graph becomes connected.

## References

* P. Erdős and A. Rényi, *On random graphs I*, Publicationes Mathematicae Debrecen 6 (1959),
  290–297.
* B. Bollobás, *Random graphs*, 2nd edition, Cambridge University Press (2001), Theorem 7.3.
* N. Curien, *A random walk among random graphs*, arXiv:2412.19752v1, Theorem 8.6.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open TauCeti.RandomGraph Topology unitInterval

namespace SimpleGraph

section Finite

variable {V : Type*} [Finite V] (p : I)

/-- On at least two vertices, `G(V, p)` is connected with at most the probability that it has no
isolated vertex. -/
theorem binomialRandom_real_setOf_connected_le_forall_not_isIsolated [Nontrivial V] :
    G(V, p).real {G | G.Connected} ≤ G(V, p).real {G | ∀ v, ¬ G.IsIsolated v} :=
  measureReal_mono fun _ hG ↦ Connected.preconnected hG |>.not_isIsolated

/-- The probability that `G(V, p)` has no isolated vertex exceeds the probability that it is
connected by at most the cut sum. Without vertices the difference is `1` and the cut sum is `0`. -/
theorem binomialRandom_real_setOf_forall_not_isIsolated_sub_connected_le [Nonempty V] :
    G(V, p).real {G | ∀ v, ¬ G.IsIsolated v} - G(V, p).real {G | G.Connected} ≤
      cutSum (Nat.card V) p := by
  have hsub : {G : SimpleGraph V | ∀ v, ¬ G.IsIsolated v} ⊆
      {G | G.Connected} ∪ {G | ¬ G.AtMostOneNontrivialComponent} := by
    intro G hG
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact .inl (.mk .of_subsingleton)
    · by_cases h : G.AtMostOneNontrivialComponent
      · exact .inl (connected_iff_atMostOneNontrivialComponent_and_forall_not_isIsolated.2 ⟨h, hG⟩)
      · exact .inr h
  rw [sub_le_iff_le_add']
  exact (measureReal_mono hsub).trans <| (measureReal_union_le _ _).trans <|
    add_le_add_right (binomialRandom_real_setOf_not_atMostOneNontrivialComponent_le p) _

end Finite

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}

/-- **Connectivity in the window (Erdős–Rényi).** If `n → ∞` and `n p - log n → c`, then the
probability that `G(V, p)` on `n` vertices is connected tends to `exp (-e^(-c))`. -/
theorem tendsto_binomialRandom_real_setOf_connected {c : ℝ}
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - log (Fintype.card (V i))) l (𝓝 c)) :
    Tendsto (fun i ↦ G(V i, p i).real {G | G.Connected}) l (𝓝 (exp (-exp (-c)))) := by
  have hiso := tendsto_binomialRandom_real_setOf_forall_not_isIsolated hV h
  have hlow := hiso.sub (tendsto_cutSum_nhds_zero_of_isBoundedUnder hV h.isBoundedUnder_ge)
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hiso ?_ ?_
  all_goals
    filter_upwards [hV.eventually_ge_atTop 2] with i hi
    have : Nontrivial (V i) := Fintype.one_lt_card_iff_nontrivial.1 hi
  · have hgap := binomialRandom_real_setOf_forall_not_isIsolated_sub_connected_le (V := V i) (p i)
    rw [Nat.card_eq_fintype_card] at hgap
    exact sub_le_comm.1 hgap
  · exact binomialRandom_real_setOf_connected_le_forall_not_isIsolated (p i)

/-- **Below the window** the random graph is disconnected: if `n p - log n → -∞`, which forces
`n → ∞`, the probability that `G(V, p)` is connected tends to `0`. -/
theorem tendsto_binomialRandom_real_setOf_connected_nhds_zero
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - log (Fintype.card (V i))) l atBot) :
    Tendsto (fun i ↦ G(V i, p i).real {G | G.Connected}) l (𝓝 0) := by
  have hV := tendsto_atTop_of_tendsto_natCast_mul_sub_log_atBot (.of_forall fun i ↦ nonneg (p i)) h
  have hlim := (tendsto_binomialRandom_real_setOf_isolatedCount_pos_nhds_one h).const_sub 1
  rw [sub_self] at hlim
  refine squeeze_zero' (.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [hV.eventually_ge_atTop 2] with i hi
  have : Nontrivial (V i) := Fintype.one_lt_card_iff_nontrivial.1 hi
  refine (binomialRandom_real_setOf_connected_le_forall_not_isIsolated (p i)).trans_eq ?_
  rw [← probReal_compl_eq_one_sub .of_discrete]
  simp [Set.compl_ofPred, isolatedCount_eq_zero_iff]

/-- **Above the window** the random graph is connected: if `n p - log n → ∞`, which forces
`n → ∞`, the probability that `G(V, p)` is connected tends to `1`. -/
theorem tendsto_binomialRandom_real_setOf_connected_nhds_one
    (h : Tendsto (fun i ↦ (Fintype.card (V i) : ℝ) * p i - log (Fintype.card (V i))) l atTop) :
    Tendsto (fun i ↦ G(V i, p i).real {G | G.Connected}) l (𝓝 1) := by
  have hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono (fun i ↦ ?_) h)
    have h₁ := mul_le_of_le_one_right (Fintype.card (V i)).cast_nonneg (le_one (p i))
    have h₂ := log_natCast_nonneg (Fintype.card (V i))
    linarith
  have hlim := ((tendsto_binomialRandom_real_setOf_isolatedCount_pos_nhds_zero h).const_sub 1).sub
    (tendsto_cutSum_nhds_zero_of_isBoundedUnder hV h.isBoundedUnder_ge_atTop)
  rw [sub_zero, sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (.of_forall fun _ ↦ measureReal_le_one)
  filter_upwards [hV.eventually_gt_atTop 0] with i hi
  have : Nonempty (V i) := Fintype.card_pos_iff.1 hi
  have hgap := binomialRandom_real_setOf_forall_not_isIsolated_sub_connected_le (V := V i) (p i)
  rw [Nat.card_eq_fintype_card] at hgap
  rw [← probReal_compl_eq_one_sub .of_discrete]
  simpa [Set.compl_ofPred, isolatedCount_eq_zero_iff] using sub_le_comm.1 hgap

/-- If `a < 1`, the probability that `G(n, p)` with `p = (a log n + b) / n`, clipped to `[0, 1]`,
is connected tends to `0`. -/
theorem tendsto_binomialRandom_logTime_real_setOf_connected_nhds_zero {a : ℝ} (ha : a < 1)
    (b : ℝ) :
    Tendsto (fun n : ℕ ↦ G(Fin n, logTime a b n).real {G | G.Connected}) atTop (𝓝 0) :=
  tendsto_binomialRandom_real_setOf_connected_nhds_zero (V := fun n ↦ Fin n)
    (by simpa using tendsto_natCast_mul_logTime_sub_log_atBot ha b)

/-- If `1 < a`, the probability that `G(n, p)` with `p = (a log n + b) / n`, clipped to `[0, 1]`,
is connected tends to `1`. -/
theorem tendsto_binomialRandom_logTime_real_setOf_connected_nhds_one {a : ℝ} (ha : 1 < a)
    (b : ℝ) :
    Tendsto (fun n : ℕ ↦ G(Fin n, logTime a b n).real {G | G.Connected}) atTop (𝓝 1) :=
  tendsto_binomialRandom_real_setOf_connected_nhds_one (V := fun n ↦ Fin n)
    (by simpa using tendsto_natCast_mul_logTime_sub_log_atTop ha b)

end SimpleGraph

namespace TauCeti.RandomGraph

open SimpleGraph

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)]

/-- **The distribution function of the time of connectivity.** Let `T` be the time at which the
edge-clock graph on `n` vertices becomes connected. If `n → ∞`, the probability that
`n T - log n ≤ x` tends to `exp (-e^(-x))`, for every real `x`. -/
theorem tendsto_clocks_real_setOf_mul_arrival_connected_sub_log_le
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) (x : ℝ) :
    Tendsto (fun i ↦ (clocks (V i)).real {U | (Fintype.card (V i) : ℝ) *
      arrival SimpleGraph.Connected U - log (Fintype.card (V i)) ≤ x}) l
      (𝓝 (exp (-exp (-x)))) := by
  have hlim := tendsto_binomialRandom_real_setOf_connected
    (p := fun i ↦ logTime 1 x (Fintype.card (V i))) hV
    (by simpa [Function.comp_def] using (tendsto_natCast_mul_logTime_sub_mul_log one_pos x).comp hV)
  refine hlim.congr' ?_
  filter_upwards [hV.eventually (eventually_natCast_mul_logTime one_pos x),
    hV.eventually_gt_atTop 0] with i hi hpos
  have : Nonempty (V i) := Fintype.card_pos_iff.1 hpos
  rw [← clocks_real_setOf_arrival_le (fun _ _ h hG ↦ hG.mono h) connected_top]
  rw [one_mul] at hi
  congr 1 with U
  simp only [mem_ofPred_eq, ← Subtype.coe_le_coe]
  rw [← mul_le_mul_iff_right₀ (Nat.cast_pos.2 hpos), hi]
  constructor <;> intro <;> linarith

/-- **The Gumbel limit of the time of connectivity.** Let `T` be the time at which the edge-clock
graph on `n` vertices becomes connected. As `n → ∞`, the centred and scaled time `n T - log n`
converges in distribution to a variable `Z` with the standard Gumbel law. -/
theorem tendstoInDistribution_mul_arrival_connected_sub_log [l.IsCountablyGenerated]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) (hZ : HasLaw Z (gumbelMeasure 0 1) μ) :
    TendstoInDistribution (fun i (U : Sym2 (V i) → I) ↦ (Fintype.card (V i) : ℝ) *
      arrival SimpleGraph.Connected U - log (Fintype.card (V i))) l Z (fun i ↦ clocks (V i)) μ := by
  have hmeas (i : ι) : Measurable fun U : Sym2 (V i) → I ↦ (Fintype.card (V i) : ℝ) *
      arrival SimpleGraph.Connected U - log (Fintype.card (V i)) :=
    ((measurable_subtypeVal.comp (measurable_arrival _)).const_mul _).sub_const _
  refine .of_tendsto_cdf (fun i ↦ (hmeas i).aemeasurable) hZ.aemeasurable fun x ↦ ?_
  rw [hZ.map_eq, cdf_gumbelMeasure_eq one_pos]
  simp_rw [Measure.cdf_map _ _ (hmeas _).aemeasurable]
  simpa [Set.preimage] using tendsto_clocks_real_setOf_mul_arrival_connected_sub_log_le hV x

end TauCeti.RandomGraph
