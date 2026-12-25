/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.AddEdges
import TauCeti.Probability.ConditionalProbability

/-!
# The increasing coupling of increasing graph indicators

Conditioning the binomial random graph `G(V, p)` on the event that a set `s` of pairs consists of
edges gives the law of the graph `G ⊔ fromEdgeSet s` obtained from `G(V, p)` by adding the pairs
of `s` as edges: this is `SimpleGraph.binomialRandom_cond_setOf_subset_edgeSet`.

Adding edges can only switch on an increasing indicator. So for every family `Y` of increasing
indicators of graphs, and every member `Y i` that is the indicator of containing `s`, the law of
`(Y G, Y (G ⊔ fromEdgeSet s))` under `G(V, p)` couples the law of `Y` with that law conditioned
on `Y i = true`, and under this coupling no indicator decreases. This is the increasing coupling
of Barbour, Holst and Janson for subgraph counts, which feeds Poisson approximation of the number
of copies of a fixed graph, for instance of the number of triangles.

## Main results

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

variable {V : Type*} (p : I) {ι : Type*} {Y : SimpleGraph V → ι → Bool}

/-- **The increasing coupling.** Let `Y` be a measurable family of indicators of graphs whose
member `Y i` is the indicator that every pair of `s` is an edge, and let `ξ` be the law of `Y`
under `G(V, p)`. If `Y i = true` has positive probability, the law of
`(Y G, Y (G ⊔ fromEdgeSet s))` under `G(V, p)` couples `ξ` with `ξ` conditioned on
`Y i = true`. -/
theorem isCoupling_map_sup_fromEdgeSet [Countable V] (hY : Measurable Y) {i : ι} {s : Set (Sym2 V)}
    (hYs : ∀ G, Y G i = true ↔ s ⊆ G.edgeSet) (hi : G(V, p).map Y {x | x i = true} ≠ 0) :
    TauCeti.IsCoupling (G(V, p).map fun G => (Y G, Y (G ⊔ fromEdgeSet s))) (G(V, p).map Y)
      ((G(V, p).map Y)[|{x | x i = true}]) := by
  have ht : MeasurableSet {x : ι → Bool | x i = true} :=
    measurableSet_eq_fun (measurable_pi_apply i) measurable_const
  have hpre : Y ⁻¹' {x | x i = true} = {G | s ⊆ G.edgeSet} := Set.ext hYs
  rw [map_apply hY ht, hpre] at hi
  rw [← map_cond_preimage hY.aemeasurable ht.nullMeasurableSet, hpre]
  exact isCoupling_map_sup_fromEdgeSet_binomialRandom p hY.aemeasurable hi

/-- Under the coupling `isCoupling_map_sup_fromEdgeSet` of a family of increasing indicators of
graphs, no indicator decreases. -/
theorem ae_le_map_sup_fromEdgeSet [Countable ι] (hY : Measurable Y) (hmono : Monotone Y)
    (s : Set (Sym2 V)) :
    ∀ᵐ z ∂G(V, p).map (fun G => (Y G, Y (G ⊔ fromEdgeSet s))), z.1 ≤ z.2 := by
  have hf : Measurable fun G : SimpleGraph V => G ⊔ fromEdgeSet s := measurable_id.sup_const _
  have hm : Measurable fun G => (Y G, Y (G ⊔ fromEdgeSet s)) := hY.prodMk (hY.comp hf)
  have : OrderClosedTopology Bool := ⟨isClosed_discrete _⟩
  have hle : MeasurableSet {z : (ι → Bool) × (ι → Bool) | z.1 ≤ z.2} := measurableSet_le'
  rw [ae_map_iff hm.aemeasurable hle]
  exact ae_of_all _ fun G => hmono le_sup_left

end SimpleGraph
