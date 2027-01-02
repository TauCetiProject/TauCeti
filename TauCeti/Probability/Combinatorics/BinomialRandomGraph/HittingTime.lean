/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Arrival
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.CutSum
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.EdgeSteps
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.PairBirth
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Threshold

/-!
# The last isolated vertex and connectivity in the random graph process

Give every pair of vertices an independent uniform arrival time in `[0, 1]`, and let `G_t` be the
graph of the pairs that have arrived by time `t` (`TauCeti.RandomGraph.atTime`). On at least two
vertices a connected graph has no isolated vertex. The converse fails exactly when two components
contain edges. This file shows that, as the number `n` of vertices tends to infinity, with
probability tending to `1` the converse holds at *every* time: the graph becomes connected at the
very moment its last isolated vertex receives an edge. This is the hitting-time theorem of
Bollobás and Thomason for connectivity.

There are two steps.

* From time `s` on, the graph keeps at most one component containing edges, at all later times at
  once, as soon as `a log n ≤ n s` for some fixed `a > 1 / 2`. At time `s` itself this fails with
  probability at most the cut sum `TauCeti.RandomGraph.cutSum n s`, and it can fail later only if
  some pair of isolated vertices is joined by an edge before either of them receives another one,
  which has probability at most `C(n, 2) (1 - s) ^ (2 n - 3) / (2 n - 3)`
  (`TauCeti.RandomGraph.clocks_real_setOf_exists_not_atMostOneNontrivialComponent_le`). Both bounds
  tend to `0`.
* At the time `s = (3 / 4) log n / n` the graph still has an isolated vertex with probability
  tending to `1`. Then neither property holds up to time `s`, and from then on the two properties
  agree by the first step.

Consequently the arrival times (`TauCeti.RandomGraph.arrival`) of connectivity and of the absence
of isolated vertices coincide with probability tending to `1`. Since almost surely every graph of
the process by edge count (`TauCeti.RandomGraph.atStep`) occurs in the process in continuous time,
the same holds at every step of the uniform random graph process: adding the edges one at a time
in a uniformly random order, with probability tending to `1` the graph with `m` edges is connected
exactly when it has no isolated vertex, for every `m` at once.

## Main results

* `TauCeti.RandomGraph.tendsto_clocks_real_setOf_forall_atMostOneNontrivialComponent_nhds_one`:
  at all times from `s` on, with `a log n ≤ n s` and `a > 1 / 2`, at most one component contains an
  edge, with probability tending to `1`.
* `TauCeti.RandomGraph.tendsto_clocks_real_setOf_forall_connected_iff_nhds_one`: with probability
  tending to `1`, at every time the graph is connected exactly when it has no isolated vertex.
* `TauCeti.RandomGraph.tendsto_clocks_real_setOf_arrival_connected_eq_nhds_one`: the times of
  connectivity and of the disappearance of the last isolated vertex coincide with probability
  tending to `1`.
* `TauCeti.RandomGraph.tendsto_clocks_real_setOf_forall_atStep_connected_iff_nhds_one`: the same at
  every step of the uniform random graph process.

## References

* B. Bollobás and A. Thomason, *Random graphs of small order*, in Random graphs '83 (Poznań, 1983),
  North-Holland Math. Stud. 118 (1985), 47–97.
* B. Bollobás, *Random Graphs*, second edition, Cambridge University Press (2001), Theorem 7.4 for
  `k = 1`.
* N. Curien, *A random walk among random graphs*, arXiv:2412.19752v1, Theorem 5.2 and its proof,
  where the estimate after the isolated vertices are gone is made at a random time. Here it is a
  bound for all times after a deterministic one.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set SimpleGraph Topology unitInterval

namespace TauCeti.RandomGraph

variable {ι : Type*} {l : Filter ι}

/-- The union bound `C(n, 2) (1 - p) ^ (2 n - 3) / (2 n - 3)` for the births of isolated pairs after
time `p`, on `n` vertices, tends to `0` if `a log n ≤ n p` with `a > 1 / 2`: it is eventually at
most `e ^ 3 / 2 * n ^ (1 - 2 a)`. -/
private theorem tendsto_choose_two_mul_one_sub_pow_div_nhds_zero {n : ι → ℕ} {p : ι → I} {a : ℝ}
    (ha : 1 / 2 < a) (hn : Tendsto n l atTop) (h : ∀ᶠ i in l, a * log (n i) ≤ n i * p i) :
    Tendsto (fun i ↦ (n i).choose 2 * (1 - p i : ℝ) ^ (2 * n i - 3) / (2 * n i - 3 : ℕ)) l
      (𝓝 0) := by
  have hlog : Tendsto (fun i ↦ exp 3 / 2 * exp ((1 - 2 * a) * log (n i))) l (𝓝 0) := by
    simpa using ((tendsto_exp_atBot.comp ((tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp hn)).const_mul_atTop_of_neg (by linarith))).const_mul
        (exp 3 / 2))
  refine squeeze_zero' ?_ ?_ hlog
  · filter_upwards with i
    have := one_sub_nonneg (p i)
    positivity
  · filter_upwards [h, hn.eventually_ge_atTop 2] with i hi hn2
    have hN2 : (2 : ℝ) ≤ n i := by exact_mod_cast hn2
    set N : ℝ := (n i : ℝ)
    set P : ℝ := (p i : ℝ)
    have hP1 : P ≤ 1 := le_one (p i)
    have hden : ((2 * n i - 3 : ℕ) : ℝ) = 2 * N - 3 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    -- `(1 - P) ^ (2 n - 3) ≤ exp (-(2 n - 3) P) ≤ exp (3 - 2 a log n)`
    have hpow : (1 - P) ^ (2 * n i - 3) ≤ exp (3 - 2 * a * log N) := by
      refine (pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg P) _).trans ?_
      rw [← exp_natCast_mul, hden, exp_le_exp]
      nlinarith
    have hfrac : N * (N - 1) / 2 / (2 * N - 3) ≤ N / 2 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    calc (n i).choose 2 * (1 - P) ^ (2 * n i - 3) / ((2 * n i - 3 : ℕ) : ℝ)
        = N * (N - 1) / 2 / (2 * N - 3) * (1 - P) ^ (2 * n i - 3) := by
          rw [Nat.cast_choose_two, hden]
          ring
      _ ≤ N / 2 * exp (3 - 2 * a * log N) := by
          gcongr
      _ = exp 3 / 2 * (exp (log N) * exp (-(2 * a * log N))) := by
          rw [exp_log (by linarith), sub_eq_add_neg, exp_add]
          ring
      _ = exp 3 / 2 * exp ((1 - 2 * a) * log N) := by
          rw [← exp_add]
          ring_nf

/-- If a vertex is still isolated at time `s` and from then on at most one component contains edges,
then at every time the graph is connected exactly when it has no isolated vertex: up to time `s`
both properties fail, and afterwards they agree. -/
private theorem connected_atTime_iff_of_isIsolated {W : Type*} [Nontrivial W]
    {U : Sym2 W → I} {s : I} {v : W} (hv : (atTime U s).IsIsolated v)
    (h : ∀ t, s ≤ t → (atTime U t).AtMostOneNontrivialComponent) (t : I) :
    (atTime U t).Connected ↔ ∀ w, ¬ (atTime U t).IsIsolated w := by
  rw [connected_iff_atMostOneNontrivialComponent_and_forall_not_isIsolated]
  rcases le_total t s with hts | hst
  · have hvt : (atTime U t).IsIsolated v := fun w hw ↦ hv w (atTime_le_atTime hts hw)
    exact iff_of_false (fun hc ↦ hc.2 v hvt) fun h ↦ h v hvt
  · exact and_iff_right (h t hst)

variable {V : ι → Type*} [∀ i, Fintype (V i)] {p : ι → I}

/-- **Failure of a single nontrivial component at some late time.** If `n → ∞` and eventually
`a log n ≤ n p` for some fixed `a > 1 / 2`, then the probability that the edge-clock graph on `n`
vertices has two components containing edges at some time `t ≥ p` tends to `0`. -/
theorem tendsto_clocks_real_setOf_exists_not_atMostOneNontrivialComponent_nhds_zero {a : ℝ}
    (ha : 1 / 2 < a) (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : ∀ᶠ i in l, a * log (Fintype.card (V i)) ≤ Fintype.card (V i) * p i) :
    Tendsto (fun i ↦ (clocks (V i)).real
      {U | ∃ t, p i ≤ t ∧ ¬ (atTime U t).AtMostOneNontrivialComponent}) l (𝓝 0) := by
  have hlim := (tendsto_cutSum_nhds_zero ha hV h).add
    (tendsto_choose_two_mul_one_sub_pow_div_nhds_zero ha hV h)
  rw [add_zero] at hlim
  refine squeeze_zero (fun i ↦ measureReal_nonneg) (fun i ↦ ?_) hlim
  simpa only [Nat.card_eq_fintype_card] using
    clocks_real_setOf_exists_not_atMostOneNontrivialComponent_le (V := V i) (p i)

/-- **A single nontrivial component at all late times.** If `n → ∞` and eventually `a log n ≤ n p`
for some fixed `a > 1 / 2`, then with probability tending to `1` the edge-clock graph on `n`
vertices has at most one component containing edges at every time `t ≥ p` simultaneously. -/
theorem tendsto_clocks_real_setOf_forall_atMostOneNontrivialComponent_nhds_one {a : ℝ}
    (ha : 1 / 2 < a) (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : ∀ᶠ i in l, a * log (Fintype.card (V i)) ≤ Fintype.card (V i) * p i) :
    Tendsto (fun i ↦ (clocks (V i)).real
      {U | ∀ t, p i ≤ t → (atTime U t).AtMostOneNontrivialComponent}) l (𝓝 1) := by
  have hlim := (tendsto_clocks_real_setOf_exists_not_atMostOneNontrivialComponent_nhds_zero
    ha hV h).const_sub 1
  rw [sub_zero] at hlim
  refine hlim.congr fun i ↦ ?_
  rw [← probReal_compl_eq_one_sub
    (measurableSet_setOf_exists_atTime (p i) fun G ↦ ¬ G.AtMostOneNontrivialComponent)]
  congr 1
  ext U
  simp

/-- **Connectivity and isolated vertices agree at all times.** If `n → ∞`, then with probability
tending to `1` the edge-clock graph on `n` vertices is, at every time, connected exactly when it has
no isolated vertex. -/
theorem tendsto_clocks_real_setOf_forall_connected_iff_nhds_one
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    Tendsto (fun i ↦ (clocks (V i)).real
      {U | ∀ t, (atTime U t).Connected ↔ ∀ v, ¬ (atTime U t).IsIsolated v}) l (𝓝 1) := by
  set s : ι → I := fun i ↦ logTime (3 / 4) 0 (Fintype.card (V i))
  -- At time `s`, there are still isolated vertices with probability tending to `1`.
  have hiso : Tendsto (fun i ↦ (clocks (V i)).real
      {U | ∀ v, ¬ (atTime U (s i)).IsIsolated v}) l (𝓝 0) := by
    have hlim := (tendsto_binomialRandom_real_setOf_isolatedCount_pos_nhds_one (p := s)
      (by simpa [Function.comp_def] using
        (tendsto_natCast_mul_logTime_sub_log_atBot (by norm_num) 0).comp hV)).const_sub 1
    rw [sub_self] at hlim
    refine hlim.congr fun i ↦ ?_
    rw [← probReal_compl_eq_one_sub .of_discrete, ← law_atTime,
      map_measureReal_apply (measurable_atTime _) .of_discrete]
    congr 1
    ext U
    simp [isolatedCount_eq_zero_iff]
  -- From time `s` on, at most one component contains edges with probability tending to `1`.
  have hlate := tendsto_clocks_real_setOf_exists_not_atMostOneNontrivialComponent_nhds_zero
    (a := 3 / 4) (p := s) (by norm_num) hV (by
      filter_upwards [hV.eventually (eventually_natCast_mul_logTime (a := 3 / 4) (by norm_num) 0)]
        with i hi
      simp [s, hi])
  have hlow := (hiso.add hlate).const_sub 1
  rw [add_zero, sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (.of_forall fun i ↦ measureReal_le_one)
  filter_upwards [hV.eventually_ge_atTop 2] with i hi
  have : Nontrivial (V i) := Fintype.one_lt_card_iff_nontrivial.1 hi
  have hmeas : MeasurableSet
      {U : Sym2 (V i) → I | ∀ t, (atTime U t).Connected ↔ ∀ v, ¬ (atTime U t).IsIsolated v} := by
    convert (measurableSet_setOf_exists_atTime (V := V i) 0
      fun G ↦ ¬ (G.Connected ↔ ∀ v, ¬ G.IsIsolated v)).compl using 1
    ext U
    simp
  -- Outside both failure events, the two properties agree at every time.
  have hsub : {U : Sym2 (V i) → I | ∀ t, (atTime U t).Connected ↔
      ∀ v, ¬ (atTime U t).IsIsolated v}ᶜ ⊆ {U | ∀ v, ¬ (atTime U (s i)).IsIsolated v} ∪
        {U | ∃ t, s i ≤ t ∧ ¬ (atTime U t).AtMostOneNontrivialComponent} := by
    intro U hU
    by_contra hU'
    simp only [mem_union, mem_ofPred_eq, not_or, not_forall, not_not, not_exists, not_and] at hU'
    obtain ⟨⟨v, hv⟩, hB⟩ := hU'
    exact hU (connected_atTime_iff_of_isIsolated hv hB)
  have := (measureReal_mono (μ := clocks (V i)) hsub).trans (measureReal_union_le _ _)
  rw [probReal_compl_eq_one_sub hmeas] at this
  linarith

/-- **The hitting-time theorem for connectivity.** If `n → ∞`, then with probability tending to `1`
the edge-clock graph on `n` vertices becomes connected at the same time as its last isolated vertex
disappears. -/
theorem tendsto_clocks_real_setOf_arrival_connected_eq_nhds_one
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    Tendsto (fun i ↦ (clocks (V i)).real
      {U | arrival Connected U = arrival (fun G ↦ ∀ v, ¬ G.IsIsolated v) U}) l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_clocks_real_setOf_forall_connected_iff_nhds_one hV) tendsto_const_nhds
    (fun i ↦ measureReal_mono fun U hU ↦ ?_) fun i ↦ measureReal_le_one
  simp only [arrival_eq_sInf]
  congr 1
  ext t
  exact hU t

/-- **The hitting-time theorem for connectivity, by edge count.** If `n → ∞`, then with probability
tending to `1`, when the edges of the complete graph on `n` vertices are added one at a time in a
uniformly random order, the graph of the first `m` edges is connected exactly when it has no
isolated vertex, for every `m` simultaneously. -/
theorem tendsto_clocks_real_setOf_forall_atStep_connected_iff_nhds_one
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    Tendsto (fun i ↦ (clocks (V i)).real
      {U | ∀ m, (atStep U m).Connected ↔ ∀ v, ¬ (atStep U m).IsIsolated v}) l (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_clocks_real_setOf_forall_connected_iff_nhds_one hV) tendsto_const_nhds
    (fun i ↦ ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
    fun i ↦ measureReal_le_one
  filter_upwards [ae_forall_exists_atTime_eq_atStep] with U hU hT m
  obtain ⟨t, ht⟩ := hU m
  exact ht ▸ hT t

end TauCeti.RandomGraph
