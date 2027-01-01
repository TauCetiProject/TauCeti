/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clocks
import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Sym.NatCard
import Mathlib.MeasureTheory.MeasurableSpace.NCard
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Data.Sym.Sym2
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.ConditionalProbability

/-!
# The random graph process by edge count

Independent uniform clocks on the pairs of vertices order the edges of the complete graph by
arrival. The graph `TauCeti.RandomGraph.atStep U m` keeps the first `m` of them: a pair enters
when fewer than `m` pairs of distinct vertices have a strictly smaller clock. This is the uniform
random graph process, whose value at step `m` is the uniform random graph `G(n, m)` with `m` edges.

The process by edge count and the process `TauCeti.RandomGraph.atTime` in continuous time run
through the same graphs, which is how statements about `G(n, p)` and `G(n, m)` are compared. The
graph at time `t`, when it has finitely many edges, as on a finite vertex type, is the graph at
step `|E|`, where `|E|` is its number of edges, for *every* choice of clocks. Conversely, on a
finite vertex type, almost surely the graph at every step occurs at some time, and the graph at
step `m` has `m` edges for all `m` up to the number of pairs of distinct vertices. Ties matter
here: if all clocks agree, then all edges enter at step one.

Permuting the pairs of distinct vertices preserves the law of the clocks. Hence every ordered list
of `m` distinct edges is equally likely to be the list of the first `m` arrivals, and every graph
with `m` edges is equally likely to be the graph at step `m`.

## Main definitions

* `TauCeti.RandomGraph.atStep`: the graph of the first `m` edges to arrive.

## Main results

* `TauCeti.RandomGraph.atStep_ncard_edgeSet_atTime`: the graph at time `t`, when it has
  finitely many edges, is the graph at the step given by its number of edges.
* `TauCeti.RandomGraph.range_atStep`: on a finite vertex type, when no pair of distinct vertices
  arrives at time zero, the graphs at the various steps are the graphs at the various times.
* `TauCeti.RandomGraph.atTime_le_atStep` and `TauCeti.RandomGraph.atStep_le_atTime`: the graph
  at time `t` is below the graph at step `m` if it has at most `m` edges, and above it if it has at
  least `m`, possibly infinitely many.
* `TauCeti.RandomGraph.binomialRandom_real_sub_le_clocks_real_setOf_atStep_mem` and
  `TauCeti.RandomGraph.clocks_real_setOf_atStep_mem_le_binomialRandom_real_add`: the probability of
  an increasing property at step `m` is between its probabilities under `G(V, p)` and `G(V, q)`, up
  to the probabilities that `G(V, p)` has more than `m` edges and `G(V, q)` fewer than `m`. The
  lower bound is for finite `V`, the upper bound for countable `V`.
* `TauCeti.RandomGraph.ncard_edgeSet_atStep` and
  `TauCeti.RandomGraph.exists_edgeSet_atStep_succ_eq_insert`: with distinct clocks, step `m` has
  `m` edges, and each step adds one edge.
* `TauCeti.RandomGraph.ae_forall_ncard_edgeSet_atStep` and
  `TauCeti.RandomGraph.ae_forall_exists_atTime_eq_atStep`: almost surely, step `m` has `m` edges
  for all `m` up to the number of pairs of distinct vertices, and every step occurs at some time.
* `TauCeti.RandomGraph.clocks_real_setOf_forall_sdiff_eq`: a given list of `m` distinct edges is
  the list of the first `m` arrivals with probability `(N - m)! / N!`, where `N` is the number of
  pairs of distinct vertices.
* `TauCeti.RandomGraph.clocks_cond_real_setOf_sdiff_eq`: given the first `m` arrivals, the next one
  is uniform on the other `N - m` pairs.
* `TauCeti.RandomGraph.clocks_real_setOf_atStep_eq`: the graph at step `m` is uniform on the graphs
  with `m` edges.

## References

* B. Bollobás, *Random Graphs*, second edition, Cambridge University Press, 2001, Chapter 2,
  for the random graph process and the model `G(n, m)`.
* N. Curien, *A random walk among random graphs*, arXiv:2412.19752v1, p. 78,
  coupling after Definition 4.7.
-/

public section

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval Set

namespace TauCeti.RandomGraph

variable {V : Type*} {U : Sym2 V → I} {m : ℕ}

/-- The graph of the first `m` pairs to arrive: a pair of distinct vertices is joined when fewer
than `m` such pairs have a strictly smaller clock. Tied pairs enter together. -/
def atStep (U : Sym2 V → I) (m : ℕ) : SimpleGraph V :=
  fromEdgeSet {e | {d | ¬ d.IsDiag ∧ U d < U e}.encard < m}

/-- The graph at step `m` is spanned by the pairs preceded by fewer than `m` others. -/
theorem atStep_def (U : Sym2 V → I) (m : ℕ) :
    atStep U m = fromEdgeSet {e | {d | ¬ d.IsDiag ∧ U d < U e}.encard < m} := (rfl)

/-- Two vertices are adjacent at step `m` exactly when they differ and fewer than `m` pairs of
distinct vertices arrive strictly before them. -/
@[simp]
theorem atStep_adj (U : Sym2 V → I) (m : ℕ) (x y : V) :
    (atStep U m).Adj x y ↔ {d | ¬ d.IsDiag ∧ U d < U s(x, y)}.encard < m ∧ x ≠ y := by
  rw [atStep_def, fromEdgeSet_adj, mem_ofPred_eq]

/-- The edges at step `m` are the pairs of distinct vertices preceded by fewer than `m` others. -/
@[simp]
theorem edgeSet_atStep (U : Sym2 V → I) (m : ℕ) :
    (atStep U m).edgeSet = {e | {d | ¬ d.IsDiag ∧ U d < U e}.encard < m} \ Sym2.diagSet := by
  rw [atStep_def, edgeSet_fromEdgeSet]

/-- Membership form of `edgeSet_atStep`, convenient when the edge is not written as a pair. -/
theorem mem_edgeSet_atStep {e : Sym2 V} :
    e ∈ (atStep U m).edgeSet ↔ {d | ¬ d.IsDiag ∧ U d < U e}.encard < m ∧ ¬ e.IsDiag := by
  simp

/-- The number of pairs arriving strictly before `e` is monotone in the clock of `e`. -/
private theorem encard_setOf_lt_le {e f : Sym2 V} (h : U e ≤ U f) :
    {d | ¬ d.IsDiag ∧ U d < U e}.encard ≤ {d | ¬ d.IsDiag ∧ U d < U f}.encard :=
  encard_le_encard (ofPred_subset_ofPred.2 fun _ hd => ⟨hd.1, hd.2.trans_le h⟩)

/-- For any fixed clocks, the graph grows with the number of steps. -/
theorem atStep_monotone (U : Sym2 V → I) : Monotone (atStep U) := by
  intro k m hkm
  rw [atStep_def, atStep_def]
  exact fromEdgeSet_mono (ofPred_subset_ofPred.2 fun _ he => he.trans_le (by exact_mod_cast hkm))

/-- Every edge present at step `k` is still present at step `m ≥ k`. -/
@[gcongr]
theorem atStep_le_atStep {k : ℕ} (hkm : k ≤ m) : atStep U k ≤ atStep U m :=
  atStep_monotone U hkm

/-- There are no edges at step zero. -/
@[simp]
theorem atStep_zero (U : Sym2 V → I) : atStep U 0 = ⊥ := by
  simp [atStep_def]

/-- After as many steps as there are pairs of distinct vertices, the graph is complete. -/
theorem atStep_eq_top [Finite V] (hm : (Nat.card V).choose 2 ≤ m) : atStep U m = ⊤ := by
  refine eq_top_iff.2 fun x y hxy => (atStep_adj U m x y).2 ⟨?_, hxy.ne⟩
  calc {d | ¬ d.IsDiag ∧ U d < U s(x, y)}.encard
      < (Sym2.diagSetᶜ : Set (Sym2 V)).encard :=
        (toFinite _).encard_lt_encard <| ssubset_iff_exists.2
          ⟨fun d hd => hd.1, s(x, y), by simpa using hxy.ne, fun h => lt_irrefl _ h.2⟩
    _ = (Nat.card V).choose 2 := by
        rw [← (toFinite _).cast_ncard_eq, Sym2.ncard_diagSet_compl]
    _ ≤ m := by exact_mod_cast hm

/-- At each fixed step, the graph is a measurable function of the clocks. -/
@[fun_prop]
theorem measurable_atStep [Countable V] (m : ℕ) :
    Measurable fun U : Sym2 V → I => atStep U m := by
  refine measurable_iff_adj.2 fun x y => ?_
  simp only [atStep_adj]
  have h : Measurable fun U : Sym2 V → I => {d | ¬ d.IsDiag ∧ U d < U s(x, y)} :=
    measurable_set_iff.2 fun d => measurable_const.and <|
      measurableSet_setOfPred.1 (measurableSet_lt (by fun_prop) (by fun_prop))
  have hlt : Measurable fun k : ℕ∞ => k < m := .of_discrete
  exact (hlt.comp (measurable_encard.comp h)).and measurable_const

/-! ### Comparison with the process in continuous time -/

/-- **Rank coupling.** The graph at time `t` is the graph at the step given by its number of edges.
This holds for all clocks, with or without ties, whenever the graph at time `t` has finitely many
edges, for example on a finite vertex type. -/
theorem atStep_ncard_edgeSet_atTime {t : I} (h : (atTime U t).edgeSet.Finite) :
    atStep U (atTime U t).edgeSet.ncard = atTime U t := by
  refine edgeSet_injective (Set.ext fun e => ?_)
  rw [mem_edgeSet_atStep, h.cast_ncard_eq]
  simp only [edgeSet_atTime, mem_sdiff, mem_ofPred_eq, Sym2.mem_diagSet]
  refine and_congr_left fun he => ⟨fun hlt => ?_, fun het => ?_⟩
  · by_contra! het
    exact hlt.not_ge <| encard_le_encard fun d hd => ⟨hd.2, hd.1.trans_lt het⟩
  · have hsub : {d | ¬ d.IsDiag ∧ U d < U e} ⊆ {d | U d ≤ t} \ Sym2.diagSet :=
      fun d hd => ⟨hd.2.le.trans het, hd.1⟩
    rw [edgeSet_atTime] at h
    exact (h.subset hsub).encard_lt_encard <|
      ssubset_iff_exists.2 ⟨hsub, e, ⟨het, he⟩, fun hd => lt_irrefl _ hd.2⟩

/-- When no pair of distinct vertices arrives at time zero, every step occurs at some time. -/
theorem exists_atTime_eq_atStep [Finite V] (hU : ∀ e : Sym2 V, ¬ e.IsDiag → 0 < U e) (m : ℕ) :
    ∃ t : I, atTime U t = atStep U m := by
  rcases (atStep U m).edgeSet.eq_empty_or_nonempty with hE | hE
  · refine ⟨0, ?_⟩
    rw [edgeSet_eq_empty.1 hE, ← edgeSet_eq_empty, edgeSet_atTime, sdiff_eq_empty]
    exact fun e he => by_contra fun hd => (hU e hd).not_ge he
  · -- The graph occurs at the last arrival among its edges.
    obtain ⟨e, he, hmax⟩ := exists_max_image _ U (toFinite _) hE
    refine ⟨U e, edgeSet_injective (Set.ext fun d => ⟨fun hd => ?_, fun hd => ?_⟩)⟩
    · rw [edgeSet_atTime] at hd
      rw [mem_edgeSet_atStep] at he ⊢
      exact ⟨(encard_setOf_lt_le hd.1).trans_lt he.1, hd.2⟩
    · rw [edgeSet_atTime]
      exact ⟨hmax d hd, (mem_edgeSet_atStep.1 hd).2⟩

/-- **The processes by time and by edge count run through the same graphs**, on a finite vertex type
when no pair of distinct vertices arrives at time zero. -/
theorem range_atStep [Finite V] (hU : ∀ e : Sym2 V, ¬ e.IsDiag → 0 < U e) :
    range (atStep U) = range (atTime U) :=
  Subset.antisymm (range_subset_iff.2 (exists_atTime_eq_atStep hU))
    (range_subset_iff.2 fun _ => ⟨_, atStep_ncard_edgeSet_atTime (toFinite _)⟩)

/-- If the graph at time `t` has at most `m` edges, then the graph at step `m` contains it. -/
theorem atTime_le_atStep {t : I} (hm : (atTime U t).edgeSet.encard ≤ m) :
    atTime U t ≤ atStep U m := by
  obtain ⟨h, hm⟩ := encard_le_coe_iff_finite_ncard_le.1 hm
  rw [← atStep_ncard_edgeSet_atTime h]
  exact atStep_le_atStep hm

/-- If the graph at time `t` has at least `m` edges, possibly infinitely many, then it contains the
graph at step `m`. -/
theorem atStep_le_atTime {t : I} (hm : m ≤ (atTime U t).edgeSet.encard) :
    atStep U m ≤ atTime U t := by
  refine edgeSet_subset_edgeSet.1 fun e he => ?_
  obtain ⟨hlt, hd⟩ := mem_edgeSet_atStep.1 he
  rw [edgeSet_atTime] at hm ⊢
  refine ⟨not_lt.1 fun het : t < U e => ?_, hd⟩
  exact (hlt.trans_le hm).not_ge <| encard_le_encard fun d hd => ⟨hd.2, hd.1.trans_lt het⟩

/-- **Transfer from `G(V, p)` to a fixed number of edges, lower bound.** An increasing property `A`
holds at step `m` with at least its probability under `G(V, p)`, less the probability that
`G(V, p)` has more than `m` edges. -/
theorem binomialRandom_real_sub_le_clocks_real_setOf_atStep_mem [Finite V]
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) (m : ℕ) (p : I) :
    G(V, p).real A - G(V, p).real {G | m < G.edgeSet.ncard} ≤
      (clocks V).real {U | atStep U m ∈ A} := by
  rw [sub_le_iff_le_add, ← law_atTime, map_measureReal_apply (measurable_atTime p) .of_discrete,
    map_measureReal_apply (measurable_atTime p) .of_discrete]
  exact (measureReal_mono fun U hU => or_iff_not_imp_right.2 fun hm =>
    hA (atTime_le_atStep (encard_le_coe_iff_finite_ncard_le.2 ⟨toFinite _, not_lt.1 hm⟩)) hU).trans
      (measureReal_union_le _ _)

/-- **Transfer from `G(V, p)` to a fixed number of edges, upper bound.** An increasing property `A`
holds at step `m` with at most its probability under `G(V, p)`, plus the probability that
`G(V, p)` has fewer than `m` edges. The edges are counted by `Set.encard`, so that a graph with
infinitely many edges does not count as having fewer than `m`; on a finite vertex type this is
`Set.ncard`, by `Set.Finite.cast_ncard_eq`. -/
theorem clocks_real_setOf_atStep_mem_le_binomialRandom_real_add [Countable V]
    {A : Set (SimpleGraph V)} (hA : IsUpperSet A) (m : ℕ) (p : I) :
    (clocks V).real {U | atStep U m ∈ A} ≤
      G(V, p).real A + G(V, p).real {G | G.edgeSet.encard < m} := by
  rw [← law_atTime]
  refine le_trans ?_ (measureReal_union_le _ _)
  exact ENNReal.toReal_mono (by finiteness) <| (measure_mono fun U hU =>
    or_iff_not_imp_right.2 fun hm => hA (atStep_le_atTime (not_lt.1 hm)) hU).trans
      (Measure.le_map_apply (measurable_atTime p).aemeasurable _)

/-! ### Distinct clocks -/

/-- If the clocks are distinct and step `m` has `m` edges, then the next step adds the earliest
pair that is not yet an edge. -/
private theorem exists_eq_insert_of_ncard [Finite V] (hU : InjOn U Sym2.diagSetᶜ)
    (hm : m < (Nat.card V).choose 2) (hcard : (atStep U m).edgeSet.ncard = m) :
    ∃ e ∉ (atStep U m).edgeSet, (atStep U (m + 1)).edgeSet = insert e (atStep U m).edgeSet := by
  have hne : (Sym2.diagSetᶜ \ (atStep U m).edgeSet).Nonempty := by
    refine sdiff_nonempty_of_ncard_lt_ncard ?_ (toFinite _)
    rwa [hcard, Sym2.ncard_diagSet_compl]
  obtain ⟨e, ⟨hed, he⟩, hmin⟩ := exists_min_image _ U (toFinite _) hne
  have hed' : ¬ e.IsDiag := hed
  have hle : (m : ℕ∞) ≤ {d | ¬ d.IsDiag ∧ U d < U e}.encard :=
    not_lt.1 fun h => he (mem_edgeSet_atStep.2 ⟨h, hed'⟩)
  -- The pairs arriving before `e` are exactly the edges present at step `m`.
  have hbefore : {d | ¬ d.IsDiag ∧ U d < U e} = (atStep U m).edgeSet := by
    ext d
    refine ⟨fun hd => by_contra fun hdE => (hmin d ⟨hd.1, hdE⟩).not_gt hd.2, fun hd => ?_⟩
    rw [mem_edgeSet_atStep] at hd
    exact ⟨hd.2, not_le.1 fun h => (hle.trans (encard_setOf_lt_le h)).not_gt hd.1⟩
  have hencard : {d | ¬ d.IsDiag ∧ U d < U e}.encard = m := by
    rw [hbefore, ← (toFinite _).cast_ncard_eq, hcard]
  refine ⟨e, he, Subset.antisymm (fun f hf => ?_) (insert_subset ?_ ?_)⟩
  · by_contra hfE
    rw [mem_insert_iff, not_or] at hfE
    rw [mem_edgeSet_atStep] at hf
    have hef : U e < U f := (hmin f ⟨hf.2, hfE.2⟩).lt_of_ne fun h => hfE.1 (hU hed hf.2 h).symm
    have hsub : insert e (atStep U m).edgeSet ⊆ {d | ¬ d.IsDiag ∧ U d < U f} := by
      rw [← hbefore]
      exact insert_subset ⟨hed', hef⟩ fun d hd => ⟨hd.1, hd.2.trans hef⟩
    refine hf.1.not_ge (le_trans ?_ (encard_le_encard hsub))
    rw [encard_insert_of_notMem he, ← hbefore, hencard, Nat.cast_succ]
  · exact mem_edgeSet_atStep.2 ⟨by rw [hencard]; exact_mod_cast m.lt_succ_self, hed'⟩
  · exact edgeSet_mono (atStep_le_atStep m.le_succ)

/-- When the clocks of the pairs of distinct vertices are distinct, step `m` has `m` edges, up to
the number of all pairs. -/
theorem ncard_edgeSet_atStep [Finite V] (hU : InjOn U Sym2.diagSetᶜ)
    (hm : m ≤ (Nat.card V).choose 2) : (atStep U m).edgeSet.ncard = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨e, he, h⟩ := exists_eq_insert_of_ncard hU hm (ih (Nat.le_of_succ_le hm))
    rw [h, ncard_insert_of_notMem he (toFinite _), ih (Nat.le_of_succ_le hm)]

/-- When the clocks of the pairs of distinct vertices are distinct, each step adds exactly one
edge until the graph is complete. -/
theorem exists_edgeSet_atStep_succ_eq_insert [Finite V] (hU : InjOn U Sym2.diagSetᶜ)
    (hm : m < (Nat.card V).choose 2) :
    ∃ e ∉ (atStep U m).edgeSet, (atStep U (m + 1)).edgeSet = insert e (atStep U m).edgeSet :=
  exists_eq_insert_of_ncard hU hm (ncard_edgeSet_atStep hU hm.le)

/-- Almost surely, step `m` has `m` edges for every `m` up to the number of pairs of distinct
vertices. -/
theorem ae_forall_ncard_edgeSet_atStep [Finite V] :
    ∀ᵐ U ∂clocks V, ∀ m ≤ (Nat.card V).choose 2, (atStep U m).edgeSet.ncard = m := by
  filter_upwards [ae_injective_clocks] with U hU m hm
  exact ncard_edgeSet_atStep hU.injOn hm

/-- Almost surely, the graph at every step occurs at some time. -/
theorem ae_forall_exists_atTime_eq_atStep [Finite V] :
    ∀ᵐ U ∂clocks V, ∀ m, ∃ t : I, atTime U t = atStep U m := by
  filter_upwards [ae_forall_mem_Ioo_clocks] with U hU m
  exact exists_atTime_eq_atStep (fun e _ => (hU e).1) m

/-! ### Laws of the arrivals -/

/-- Relabelling the clocks by a permutation of the pairs of distinct vertices relabels the edges
at every step. -/
private theorem edgeSet_atStep_comp (U : Sym2 V → I) {τ : Equiv.Perm (Sym2 V)}
    (hτ : ∀ e, (τ e).IsDiag ↔ e.IsDiag) (m : ℕ) :
    (atStep (U ∘ τ) m).edgeSet = τ ⁻¹' (atStep U m).edgeSet := by
  ext e
  have h : {d | ¬ d.IsDiag ∧ (U ∘ τ) d < (U ∘ τ) e} = τ ⁻¹' {d | ¬ d.IsDiag ∧ U d < U (τ e)} := by
    ext d
    simp [hτ]
  rw [mem_preimage, mem_edgeSet_atStep, mem_edgeSet_atStep, hτ, h,
    encard_preimage_of_bijective τ.bijective]

/-- Events about the edge sets at all steps have the same probability after a permutation of the
pairs of distinct vertices. -/
private theorem clocks_real_setOf_comp {τ : Equiv.Perm (Sym2 V)}
    (hτ : ∀ e, (τ e).IsDiag ↔ e.IsDiag) (P : (ℕ → Set (Sym2 V)) → Prop)
    (hP : MeasurableSet {U : Sym2 V → I | P fun m => (atStep U m).edgeSet}) :
    (clocks V).real {U | P fun m => τ ⁻¹' (atStep U m).edgeSet} =
      (clocks V).real {U | P fun m => (atStep U m).edgeSet} := by
  rw [← (measurePreserving_clocks_comp τ.injective).measureReal_preimage hP.nullMeasurableSet]
  simp only [preimage_ofPred_eq, edgeSet_atStep_comp _ hτ]

/-- **The uniform random graph.** For `m` at most the number `N` of pairs of distinct vertices, the
graph at step `m` is each graph with `m` edges with probability `1 / N.choose m`, and is any
other graph with probability zero. -/
theorem clocks_real_setOf_atStep_eq [Finite V] (hm : m ≤ (Nat.card V).choose 2)
    (G : SimpleGraph V) :
    (clocks V).real {U | atStep U m = G} =
      if G.edgeSet.ncard = m then (((Nat.card V).choose 2).choose m : ℝ)⁻¹ else 0 := by
  have hae := ae_forall_ncard_edgeSet_atStep (V := V)
  split_ifs with hG
  · let s : Finset (SimpleGraph V) := (toFinite {H | H.edgeSet.ncard = m}).toFinset
    have hs {H : SimpleGraph V} : H ∈ s ↔ H.edgeSet.ncard = m := by simp [s]
    have hcard : s.card = ((Nat.card V).choose 2).choose m := by
      rw [← ncard_eq_toFinset_card, ncard_ofPred, card_ncard_edgeSet_eq]
    have hpre (H : SimpleGraph V) :
        (fun U : Sym2 V → I => atStep U m) ⁻¹' {H} = {U | atStep U m = H} := by
      ext U
      rw [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
    have hmeas (H : SimpleGraph V) : MeasurableSet {U : Sym2 V → I | atStep U m = H} :=
      hpre H ▸ measurable_atStep m (measurableSet_singleton H)
    rw [← hcard, ← hpre]
    refine measureReal_preimage_singleton_eq_inv_card (fun H _ => (hpre H).symm ▸ hmeas H)
      (hae.mono fun U hU => hs.2 (hU m hm)) fun H hH => ?_
    obtain ⟨τ, hτ, hτH⟩ := exists_perm_preimage_edgeSet_eq_of_ncard_eq (hG.trans (hs.1 hH).symm)
    have hP := clocks_real_setOf_comp hτ (fun E => E m = G.edgeSet)
      (by simpa only [edgeSet_inj] using hmeas G)
    have hiff (U : Sym2 V → I) : τ ⁻¹' (atStep U m).edgeSet = G.edgeSet ↔ atStep U m = H := by
      rw [← hτH, τ.surjective.preimage_injective.eq_iff, edgeSet_inj]
    simpa only [hpre, hiff, edgeSet_inj] using hP
  · refine (measureReal_eq_zero_iff (by finiteness)).2 (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hae] with U hU hUG
    exact hG (hUG ▸ hU m hm)

/-- The event that the first arrivals are a given list of pairs is measurable. -/
private theorem measurableSet_setOf_forall_sdiff_eq [Finite V] (e : Fin m → Sym2 V) :
    MeasurableSet {U : Sym2 V → I | ∀ i : Fin m,
      (atStep U (i + 1)).edgeSet \ (atStep U i).edgeSet = {e i}} := by
  simp only [ofPred_forall]
  exact .iInter fun i => ((measurable_atStep (V := V) (i + 1)).prodMk (measurable_atStep i))
    (.of_discrete (s := {p : SimpleGraph V × SimpleGraph V | p.1.edgeSet \ p.2.edgeSet = {e i}}))

/-- With distinct clocks, the first `m` arrivals form a list of distinct pairs. -/
private theorem exists_embedding_forall_sdiff_eq [Finite V] (hU : InjOn U Sym2.diagSetᶜ)
    (hm : m ≤ (Nat.card V).choose 2) :
    ∃ e : Fin m ↪ {e : Sym2 V // ¬ e.IsDiag}, ∀ i : Fin m,
      (atStep U (i + 1)).edgeSet \ (atStep U i).edgeSet = {(e i : Sym2 V)} := by
  choose e he hins using fun i : Fin m =>
    exists_edgeSet_atStep_succ_eq_insert hU (i.isLt.trans_le hm)
  have hmem (i : Fin m) : e i ∈ (atStep U (i + 1)).edgeSet := hins i ▸ mem_insert _ _
  have hinj : Function.Injective e := .of_lt_imp_ne fun i j hij h =>
    he j (h ▸ edgeSet_mono (atStep_le_atStep (Nat.succ_le_of_lt hij)) (hmem i))
  let g (i : Fin m) : {e : Sym2 V // ¬ e.IsDiag} :=
    ⟨e i, (atStep U _).not_isDiag_of_mem_edgeSet (hmem i)⟩
  have hg : Function.Injective g := fun _ _ h => hinj (congrArg Subtype.val h)
  refine ⟨⟨g, hg⟩, fun i => ?_⟩
  simp only [hins i, insert_sdiff_of_notMem _ (he i), Set.sdiff_self, insert_empty_eq,
    Function.Embedding.coeFn_mk, g]

/-- **Ordered prefixes.** Let `N` be the number of pairs of distinct vertices. For distinct such
pairs `e 0, …, e (m - 1)`, the first `m` steps add exactly these edges, in this order, with
probability `(N - m)! / N!`. -/
theorem clocks_real_setOf_forall_sdiff_eq [Finite V] (e : Fin m ↪ Sym2 V)
    (he : ∀ i, ¬ (e i).IsDiag) :
    (clocks V).real {U | ∀ i : Fin m,
      (atStep U (i + 1)).edgeSet \ (atStep U i).edgeSet = {e i}} =
      (((Nat.card V).choose 2 - m).factorial : ℝ) / ((Nat.card V).choose 2).factorial := by
  classical
  have := Fintype.ofFinite V
  have hN : Fintype.card {e : Sym2 V // ¬ e.IsDiag} = (Nat.card V).choose 2 := by
    rw [Sym2.card_subtype_not_diag, Nat.card_eq_fintype_card]
  have hm : m ≤ (Nat.card V).choose 2 := by
    simpa using Sym2.natCard_le_choose_two_of_forall_not_isDiag e.injective he
  let v (a : Fin m ↪ {e : Sym2 V // ¬ e.IsDiag}) (i : Fin m) : Set (Sym2 V) := {(a i : Sym2 V)}
  have hv : Function.Injective v := fun a b h => DFunLike.ext _ _ fun i =>
    Subtype.ext (singleton_injective (congrFun h i))
  let f (U : Sym2 V → I) (i : Fin m) : Set (Sym2 V) :=
    (atStep U (i + 1)).edgeSet \ (atStep U i).edgeSet
  have hfv (U a) : f U = v a ↔ ∀ i : Fin m,
      (atStep U (i + 1)).edgeSet \ (atStep U i).edgeSet = {(a i : Sym2 V)} := by
    simp only [f, v, funext_iff]
  have hf (a) : f ⁻¹' {v a} = {U | ∀ i : Fin m,
      (atStep U (i + 1)).edgeSet \ (atStep U i).edgeSet = {(a i : Sym2 V)}} := by
    ext U
    rw [mem_preimage, mem_singleton_iff, mem_ofPred_eq, hfv]
  have key := measureReal_preimage_singleton_eq_inv_card (μ := clocks V) (X := f)
    (s := Finset.univ.map ⟨v, hv⟩) (y := v (e.codRestrict {d | ¬ d.IsDiag} he)) ?_ ?_ ?_
  · rw [Finset.card_map, Finset.card_univ, Fintype.card_embedding_eq, hN, Fintype.card_fin, hf]
      at key
    refine key.trans ?_
    rw [← Nat.factorial_mul_descFactorial hm, Nat.cast_mul]
    field_simp
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, Function.Embedding.coeFn_mk, hf]
    exact fun a => measurableSet_setOf_forall_sdiff_eq _
  · filter_upwards [ae_injective_clocks] with U hU
    obtain ⟨a, ha⟩ := exists_embedding_forall_sdiff_eq hU.injOn hm
    exact Finset.mem_map.2 ⟨a, Finset.mem_univ _, ((hfv U a).2 ha).symm⟩
  · simp only [Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, Function.Embedding.coeFn_mk, hf]
    intro a
    obtain ⟨τ, hτ, hτa⟩ := exists_perm_apply_eq_of_eq_iff Sym2.IsDiag
      (a := e) (b := fun i => (a i : Sym2 V))
      (fun _ _ => by rw [e.injective.eq_iff, Subtype.coe_inj, a.injective.eq_iff])
      fun i => propext (iff_of_false (he i) (a i).property)
    refine Eq.trans ?_ (clocks_real_setOf_comp (fun x => iff_of_eq (hτ x))
      (fun E => ∀ i : Fin m, E (i + 1) \ E i = {e i}) (measurableSet_setOf_forall_sdiff_eq _))
    have hpre (x : Sym2 V) : τ ⁻¹' {τ x} = {x} := by ext; simp
    simp only [← preimage_sdiff, ← hτa, ← hpre (e _), τ.surjective.preimage_injective.eq_iff]

/-- **The next arrival is uniform.** Let `N` be the number of pairs of distinct vertices. Given
that the first `m` steps add the distinct edges `e 0, …, e (m - 1)`, in this order, every other
pair `d` of distinct vertices is added next with probability `1 / (N - m)`. -/
theorem clocks_cond_real_setOf_sdiff_eq [Finite V] (e : Fin m ↪ Sym2 V)
    (he : ∀ i, ¬ (e i).IsDiag) {d : Sym2 V} (hd : ¬ d.IsDiag) (hde : d ∉ range e) :
    (clocks V)[|{U | ∀ i : Fin m,
        (atStep U (i + 1)).edgeSet \ (atStep U i).edgeSet = {e i}}].real
      {U | (atStep U (m + 1)).edgeSet \ (atStep U m).edgeSet = {d}} =
      (((Nat.card V).choose 2 - m : ℕ) : ℝ)⁻¹ := by
  have hd' : ∀ i, ¬ (Fin.Embedding.snoc e hde i).IsDiag :=
    Fin.lastCases (by simpa using hd) (by simpa using he)
  have h := clocks_real_setOf_forall_sdiff_eq (Fin.Embedding.snoc e hde) hd'
  have hm : m + 1 ≤ (Nat.card V).choose 2 := by
    simpa using Sym2.natCard_le_choose_two_of_forall_not_isDiag
      (Fin.Embedding.snoc e hde).injective hd'
  simp only [Fin.forall_fin_succ', Fin.Embedding.snoc_castSucc, Fin.Embedding.snoc_last,
    Fin.val_castSucc, Fin.val_last, ofPred_and] at h
  rw [cond_real_apply (measurableSet_setOf_forall_sdiff_eq e).nullMeasurableSet, h,
    clocks_real_setOf_forall_sdiff_eq e he]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_succ_le hm)
  rw [show (Nat.card V).choose 2 - m = k + 1 by lia,
    show (Nat.card V).choose 2 - (m + 1) = k by lia, Nat.factorial_succ, Nat.cast_mul]
  have := Nat.cast_ne_zero (R := ℝ).2 (Nat.factorial_ne_zero ((Nat.card V).choose 2))
  have := Nat.cast_ne_zero (R := ℝ).2 k.factorial_ne_zero
  field_simp

end TauCeti.RandomGraph
