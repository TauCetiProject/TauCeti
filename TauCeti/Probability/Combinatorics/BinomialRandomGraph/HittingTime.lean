/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.AtMostOneNontrivialComponent
public import TauCeti.Combinatorics.SimpleGraph.IsolatedCount
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Arrival
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LogTime
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.CutSum
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.PairBirth
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Threshold

/-!
# The random graph becomes connected when its last isolated vertex disappears

Add the edges of the complete graph on `n` vertices one at a time in uniformly random order. A
connected graph on at least two vertices has no isolated vertex, so connectivity cannot arrive
before the last isolated vertex disappears. This file proves that, with probability tending to `1`
as `n → ∞`, the two happen at the same instant.

The order of the edges is given by the independent uniform clocks `TauCeti.RandomGraph.clocks`. The
argument looks at the time `s = 3 log n / (4 n)`. With high probability there still is an isolated
vertex at time `s`, so that neither property has arrived. Also with high probability, all vertices
of positive degree lie in one component at *every* time `t ≥ s`, and for such graphs connectivity
and the absence of isolated vertices are the same. The second statement holds from
`a log n / n` on, for every `a > 1 / 2`. It concerns all later times at once, which is what makes it
applicable at the random time when the last isolated vertex disappears.

## Main results

* `TauCeti.RandomGraph.tendsto_clocks_real_setOf_forall_atMostOneNontrivialComponent_nhds_one`: with
  probability tending to `1`, all vertices of positive degree lie in one component at every time
  after `a log n / n`, for `a > 1 / 2`. The case of the times `TauCeti.RandomGraph.logTime a b n`
  is `tendsto_clocks_real_setOf_forall_logTime_le_atMostOneNontrivialComponent_nhds_one`.
* `TauCeti.RandomGraph.tendsto_clocks_real_setOf_arrival_connected_eq_nhds_one`: with probability
  tending to `1`, connectivity arrives at the time when the last isolated vertex disappears.
* `TauCeti.RandomGraph.tendsto_clocks_real_setOf_forall_atStep_connected_iff_nhds_one`: with
  probability tending to `1`, at every step of the process by edge count the graph is connected
  exactly when it has no isolated vertex.

## References

* B. Bollobás, *Random graphs*, 2nd edition, Cambridge University Press (2001), Theorem 7.4, whose
  case `k = 1` is the hitting-time theorem.
* N. Curien, *A random walk among random graphs*, arXiv:2412.19752v1, Theorem 5.2.
-/

public section

open Filter MeasureTheory Real SimpleGraph Topology unitInterval

namespace TauCeti.RandomGraph

/-- Suppose that the graph has an isolated vertex at time `s`, and at most one nontrivial component
at every time `t ≥ s`. Then at all times, before and after `s`, the graph is connected exactly when
it has no isolated vertex. -/
theorem connected_atTime_iff_forall_not_isIsolated {V : Type*} [Nontrivial V] {U : Sym2 V → I}
    {s : I} (hs : ∃ v, (atTime U s).IsIsolated v)
    (h : ∀ t, s ≤ t → (atTime U t).AtMostOneNontrivialComponent) (t : I) :
    (atTime U t).Connected ↔ ∀ v, ¬ (atTime U t).IsIsolated v := by
  refine ⟨fun ht ↦ ht.preconnected.not_isIsolated, fun ht ↦ ?_⟩
  obtain ⟨v, hv⟩ := hs
  have hst : s ≤ t := le_of_not_ge fun hts ↦ ht v fun w hw ↦ hv w (atTime_le_atTime hts hw)
  exact connected_iff_atMostOneNontrivialComponent_and_forall_not_isIsolated.2 ⟨h t hst, ht⟩

section Asymptotics

variable {ι : Type*} {l : Filter ι} {V : ι → Type*} [∀ i, Fintype (V i)]

/-- **One nontrivial component at all late times.** If `n → ∞` and eventually `a log n ≤ n s` for
some fixed `a > 1 / 2`, then with probability tending to `1` the edge-clock graph on `n` vertices
has all its vertices of positive degree in one component, simultaneously at all times `t ≥ s`. -/
theorem tendsto_clocks_real_setOf_forall_atMostOneNontrivialComponent_nhds_one {s : ι → I} {a : ℝ}
    (ha : 1 / 2 < a) (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop)
    (h : ∀ᶠ i in l, a * log (Fintype.card (V i)) ≤ Fintype.card (V i) * s i) :
    Tendsto (fun i ↦ (clocks (V i)).real
      {U | ∀ t, s i ≤ t → (atTime U t).AtMostOneNontrivialComponent}) l (𝓝 1) := by
  have hlim := ((tendsto_cutSum_nhds_zero ha hV h).const_mul 2).const_sub 1
  rw [mul_zero, sub_zero] at hlim
  have hlog : Tendsto (fun i ↦ a * log (Fintype.card (V i))) l atTop :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hV)).const_mul_atTop
      (one_half_pos.trans ha)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (.of_forall fun i ↦ measureReal_le_one)
  filter_upwards [h, hlog.eventually_ge_atTop 1] with i hi hi₁
  rw [← Nat.card_eq_fintype_card] at hi hi₁ ⊢
  refine le_trans (sub_le_sub_left ?_ 1) (Measure.one_sub_measureReal_compl_le (clocks (V i)) _)
  simpa only [Set.compl_ofPred, not_forall, exists_prop] using
    clocks_real_setOf_exists_not_atMostOneNontrivialComponent_le_two_mul_cutSum (hi₁.trans hi)

/-- For `a > 1 / 2`, with probability tending to `1` the edge-clock graph on `n` vertices has all
its vertices of positive degree in one component, simultaneously at all times `t` from
`(a log n + b) / n`, clipped to `[0, 1]`, on. -/
theorem tendsto_clocks_real_setOf_forall_logTime_le_atMostOneNontrivialComponent_nhds_one {a : ℝ}
    (ha : 1 / 2 < a) (b : ℝ) :
    Tendsto (fun n : ℕ ↦ (clocks (Fin n)).real
      {U | ∀ t, logTime a b n ≤ t → (atTime U t).AtMostOneNontrivialComponent}) atTop (𝓝 1) := by
  obtain ⟨a', ha', haa'⟩ := exists_between ha
  exact tendsto_clocks_real_setOf_forall_atMostOneNontrivialComponent_nhds_one
    (V := fun n ↦ Fin n) ha' (by simp only [Fintype.card_fin]; exact tendsto_id)
    (by simpa using eventually_mul_log_le_natCast_mul_logTime haa' b)

/-- The absence of isolated vertices is an increasing property. -/
private theorem monotone_isolatedCount_eq_zero {V : Type*} [Fintype V] :
    Monotone fun G : SimpleGraph V ↦ G.isolatedCount = 0 :=
  fun _ _ h hG ↦ Nat.le_zero.1 ((isolatedCount_antitone h).trans_eq hG)

/-- **The hitting time of connectivity.** As `n → ∞`, with probability tending to `1` the edge-clock
graph on `n` vertices becomes connected at the exact time when its last isolated vertex
disappears. -/
theorem tendsto_clocks_real_setOf_arrival_connected_eq_nhds_one
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    Tendsto (fun i ↦ (clocks (V i)).real {U | arrival SimpleGraph.Connected U =
      arrival (fun G ↦ G.isolatedCount = 0) U}) l (𝓝 1) := by
  let s (i : ι) : I := logTime (3 / 4) 0 (Fintype.card (V i))
  -- At time `s` there is an isolated vertex, and from then on at most one nontrivial component.
  have hiso : Tendsto (fun i ↦ (clocks (V i)).real {U | 0 < (atTime U (s i)).isolatedCount}) l
      (𝓝 1) := by
    refine (tendsto_binomialRandom_real_setOf_isolatedCount_pos_nhds_one (p := s)
      ((tendsto_natCast_mul_logTime_sub_log_atBot (by norm_num) 0).comp hV)).congr fun i ↦ ?_
    rw [← law_atTime, map_measureReal_apply (measurable_atTime _) .of_discrete,
      Set.preimage_ofPred_eq]
  have hlate := tendsto_clocks_real_setOf_forall_atMostOneNontrivialComponent_nhds_one (s := s)
    (a := 5 / 8) (by norm_num) hV
    (hV.eventually (eventually_mul_log_le_natCast_mul_logTime (by norm_num) 0))
  have hlim := (hiso.add hlate).sub_const 1
  rw [add_sub_cancel_right] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (.of_forall fun i ↦ measureReal_le_one)
  filter_upwards [hV.eventually_ge_atTop 2] with i hi
  have : Nontrivial (V i) := Fintype.one_lt_card_iff_nontrivial.1 hi
  have hmeas : MeasurableSet {U : Sym2 (V i) → I | 0 < (atTime U (s i)).isolatedCount} :=
    measurableSet_lt measurable_const ((Measurable.of_discrete (f := isolatedCount)).comp
      (measurable_atTime (s i)))
  rw [sub_le_iff_le_add, ← measureReal_union_add_inter' hmeas, add_comm]
  refine add_le_add (measureReal_mono fun U ⟨hU, hU'⟩ ↦ ?_) measureReal_le_one
  rw [Set.mem_ofPred_eq, arrival_eq_arrival_iff (fun _ _ h hG ↦ hG.mono h) connected_top
    monotone_isolatedCount_eq_zero isolatedCount_top]
  simp only [isolatedCount_eq_zero_iff]
  refine connected_atTime_iff_forall_not_isIsolated ?_ hU'
  simpa [isolatedCount_eq_zero_iff] using (Nat.pos_iff_ne_zero.1 hU)

/-- **The hitting time of connectivity, by edge count.** As `n → ∞`, with probability tending to `1`
every step `m` of the random graph process on `n` vertices satisfies: the graph of the first `m`
edges is connected exactly when it has no isolated vertex. -/
theorem tendsto_clocks_real_setOf_forall_atStep_connected_iff_nhds_one
    (hV : Tendsto (fun i ↦ Fintype.card (V i)) l atTop) :
    Tendsto (fun i ↦ (clocks (V i)).real
      {U | ∀ m, (atStep U m).Connected ↔ (atStep U m).isolatedCount = 0}) l (𝓝 1) := by
  refine (tendsto_clocks_real_setOf_arrival_connected_eq_nhds_one hV).congr' ?_
  filter_upwards [hV.eventually_ge_atTop 2] with i hi
  have : Nontrivial (V i) := Fintype.one_lt_card_iff_nontrivial.1 hi
  refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
  exact ae_arrival_eq_arrival_iff_forall_atStep (fun _ _ h hG ↦ hG.mono h) connected_top
    monotone_isolatedCount_eq_zero isolatedCount_top

end Asymptotics

end TauCeti.RandomGraph
