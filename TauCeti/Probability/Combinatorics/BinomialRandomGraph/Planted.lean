/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import TauCeti.Probability.ConditionalProbability

/-!
# Planting edges in the binomial random graph

Conditioning the binomial random graph `G(V, p)` on the event that a set `s` of pairs consists of
edges gives the law of the graph `G ⊔ fromEdgeSet s` obtained from `G(V, p)` by adding the pairs
of `s` as edges. The event `s ⊆ G.edgeSet` reads only the edge indicators of the pairs in `s`,
while `G ⊔ fromEdgeSet s` reads only the indicators of the pairs outside `s`; the edge indicators
are independent, and on the event the two graphs agree.

Adding edges can only switch on an increasing indicator. So for every family `Y` of increasing
indicators of graphs, and every member `Y i` that is the indicator of containing `s`, the law of
`(Y G, Y (G ⊔ fromEdgeSet s))` under `G(V, p)` couples the law of `Y` with that law conditioned
on `Y i = true`, and under this coupling no indicator decreases. This is the increasing coupling
of Barbour, Holst and Janson for subgraph counts, which feeds Poisson approximation of the number
of copies of a fixed graph, for instance of the number of triangles.

## Main results

* `SimpleGraph.binomialRandom_restrict_setOf_subset_edgeSet` — the restriction of `G(V, p)` to the
  event that `s` consists of edges is the probability of that event times the law of
  `G ⊔ fromEdgeSet s`;
* `SimpleGraph.binomialRandom_cond_setOf_subset_edgeSet` — when the event has positive
  probability, `G(V, p)` conditioned on it is the law of `G ⊔ fromEdgeSet s`;
* `SimpleGraph.isCoupling_map_sup_fromEdgeSet` — the increasing coupling of a family of graph
  indicators with its law conditioned on containing `s`;
* `SimpleGraph.ae_le_map_sup_fromEdgeSet` — under that coupling no increasing indicator
  decreases.

## References

* Nathan Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210-293,
  Theorem 4.15 and its proof (arXiv:1109.1880v1), after A. D. Barbour, L. Holst and S. Janson,
  *Poisson approximation* (1992).
-/

public section

open MeasureTheory Measure ProbabilityTheory unitInterval TauCeti.Probability

namespace SimpleGraph

variable {V : Type*} [Countable V]

/-- The event that every pair of `s` is an edge reads only the edge indicators of the pairs in
`s`. -/
private theorem measurableSet_blockSigma_setOf_subset_edgeSet (s : Set (Sym2 V)) :
    MeasurableSet[blockSigma (fun (e : Sym2 V) (G : SimpleGraph V) => e ∈ G.edgeSet) s]
      {G | s ⊆ G.edgeSet} := by
  have h : {G : SimpleGraph V | s ⊆ G.edgeSet} =
      ⋂ e ∈ s, (fun G : SimpleGraph V => e ∈ G.edgeSet) ⁻¹' {True} := by
    ext G
    simp [Set.subset_def]
  rw [h]
  exact MeasurableSet.biInter s.to_countable fun e he =>
    measurable_blockSigma_of_mem (Z := fun (e : Sym2 V) (G : SimpleGraph V) => e ∈ G.edgeSet) he
      (measurableSet_singleton True)

omit [Countable V] in
/-- Adding the pairs of `s` as edges reads only the edge indicators of the pairs outside `s`. -/
private theorem measurable_blockSigma_sup_fromEdgeSet (s : Set (Sym2 V)) :
    Measurable[blockSigma (fun (e : Sym2 V) (G : SimpleGraph V) => e ∈ G.edgeSet) sᶜ]
      fun G => G ⊔ fromEdgeSet s :=
  measurable_iff_adj.2 fun x y => by
    by_cases h : s(x, y) ∈ s
    · have hc : (fun G : SimpleGraph V => (G ⊔ fromEdgeSet s).Adj x y) = fun _ => x ≠ y := by
        funext G
        simp only [sup_adj, fromEdgeSet_adj, h, true_and, eq_iff_iff]
        exact ⟨fun h' => h'.elim Adj.ne id, Or.inr⟩
      rw [hc]
      exact measurable_const
    · have hc : (fun G : SimpleGraph V => (G ⊔ fromEdgeSet s).Adj x y) =
          fun G => s(x, y) ∈ G.edgeSet := by
        funext G
        simp [h]
      rw [hc]
      exact measurable_blockSigma_of_mem (Z := fun (e : Sym2 V) (G : SimpleGraph V) =>
        e ∈ G.edgeSet) h

variable (p : I)

/-- **Planting edges.** Restricting `G(V, p)` to the event that every pair of `s` is an edge gives
the probability of that event times the law of the graph obtained from `G(V, p)` by adding the
pairs of `s` as edges. Both sides vanish when `s` contains a diagonal pair. -/
theorem binomialRandom_restrict_setOf_subset_edgeSet (s : Set (Sym2 V)) :
    G(V, p).restrict {G | s ⊆ G.edgeSet} =
      G(V, p) {G | s ⊆ G.edgeSet} • G(V, p).map (· ⊔ fromEdgeSet s) := by
  have hf := measurable_blockSigma_sup_fromEdgeSet s
  have hf' : Measurable fun G : SimpleGraph V => G ⊔ fromEdgeSet s := measurable_id.sup_const _
  have hind := indep_blockSigma_of_disjoint (iIndepFun_mem_edgeSet_binomialRandom p)
    measurable_mem_edgeSet_apply (disjoint_compl_right (a := s))
  ext B hB
  rw [restrict_apply hB, smul_apply, map_apply hf' hB, smul_eq_mul]
  -- On the event, adding the pairs of `s` does not change the graph.
  have hBE : B ∩ {G | s ⊆ G.edgeSet} =
      {G | s ⊆ G.edgeSet} ∩ (fun G => G ⊔ fromEdgeSet s) ⁻¹' B := by
    ext G
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hG, hs⟩
      exact ⟨hs, by rwa [sup_eq_left.2 ((fromEdgeSet_le _).2 (Set.sdiff_subset.trans hs))]⟩
    · rintro ⟨hs, hG⟩
      exact ⟨by rwa [sup_eq_left.2 ((fromEdgeSet_le _).2 (Set.sdiff_subset.trans hs))] at hG, hs⟩
  rw [hBE]
  exact (Indep_iff _ _ _).1 hind _ _ (measurableSet_blockSigma_setOf_subset_edgeSet s) (hf hB)

/-- **Planting edges.** Conditioned on the event that every pair of `s` is an edge, `G(V, p)` is
the law of the graph obtained from `G(V, p)` by adding the pairs of `s` as edges. -/
theorem binomialRandom_cond_setOf_subset_edgeSet {s : Set (Sym2 V)}
    (hs : G(V, p) {G | s ⊆ G.edgeSet} ≠ 0) :
    G(V, p)[|{G | s ⊆ G.edgeSet}] = G(V, p).map (· ⊔ fromEdgeSet s) := by
  rw [ProbabilityTheory.cond, binomialRandom_restrict_setOf_subset_edgeSet, smul_smul,
    ENNReal.inv_mul_cancel hs (measure_ne_top _ _), one_smul]

variable {ι : Type*} {Y : SimpleGraph V → ι → Bool}

/-- **The increasing coupling.** Let `Y` be a measurable family of indicators of graphs whose
member `Y i` is the indicator that every pair of `s` is an edge, and let `ξ` be the law of `Y`
under `G(V, p)`. If `Y i = true` has positive probability, the law of
`(Y G, Y (G ⊔ fromEdgeSet s))` under `G(V, p)` couples `ξ` with `ξ` conditioned on
`Y i = true`. -/
theorem isCoupling_map_sup_fromEdgeSet (hY : Measurable Y) {i : ι} {s : Set (Sym2 V)}
    (hYs : ∀ G, Y G i = true ↔ s ⊆ G.edgeSet) (hi : G(V, p).map Y {x | x i = true} ≠ 0) :
    TauCeti.IsCoupling (G(V, p).map fun G => (Y G, Y (G ⊔ fromEdgeSet s))) (G(V, p).map Y)
      ((G(V, p).map Y)[|{x | x i = true}]) := by
  have hf : Measurable fun G : SimpleGraph V => G ⊔ fromEdgeSet s := measurable_id.sup_const _
  have ht : MeasurableSet {x : ι → Bool | x i = true} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hpre : Y ⁻¹' {x | x i = true} = {G | s ⊆ G.edgeSet} := Set.ext hYs
  rw [map_apply hY ht, hpre] at hi
  refine TauCeti.isCoupling_map_prodMk_of_aemeasurable hY.aemeasurable (hY.comp hf).aemeasurable
    rfl ?_
  rw [← map_cond_preimage hY.aemeasurable ht.nullMeasurableSet, hpre,
    binomialRandom_cond_setOf_subset_edgeSet p hi, Measure.map_map hY hf, Function.comp_def]

omit [Countable V] in
/-- Under the coupling `isCoupling_map_sup_fromEdgeSet` of a family of increasing indicators of
graphs, no indicator decreases. -/
theorem ae_le_map_sup_fromEdgeSet [Countable ι] (hY : Measurable Y) (hmono : Monotone Y)
    (s : Set (Sym2 V)) :
    ∀ᵐ z ∂G(V, p).map (fun G => (Y G, Y (G ⊔ fromEdgeSet s))), z.1 ≤ z.2 := by
  have hf : Measurable fun G : SimpleGraph V => G ⊔ fromEdgeSet s := measurable_id.sup_const _
  have hm : Measurable fun G => (Y G, Y (G ⊔ fromEdgeSet s)) := hY.prodMk (hY.comp hf)
  have hle : MeasurableSet {z : (ι → Bool) × (ι → Bool) | z.1 ≤ z.2} := by
    simp only [Pi.le_def, Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => measurableSet_setOfPred.2 ?_
    have h : Measurable fun z : (ι → Bool) × (ι → Bool) => (z.1 j, z.2 j) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
    exact (Measurable.of_discrete (f := fun b : Bool × Bool => b.1 ≤ b.2)).comp h
  rw [ae_map_iff hm.aemeasurable hle]
  exact ae_of_all _ fun G => hmono le_sup_left

end SimpleGraph
