/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.AldousBroder
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.RootedTreeChain
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.TransferCurrent

/-!
# First-entrance trees of random walks on small networks

The Aldous–Broder theorem `TauCeti.ElectricalNetwork.map_firstEntranceTree` in examples. The random
walk of a network may start at any vertex, or from any initial probability law.

* On the complete graph on `n` vertices, each of Cayley's `n ^ (n - 2)` trees has probability
  `1 / n ^ (n - 2)`; on the triangle, `1/3`.
* On the triangle with conductances `c(0, 1) = 1`, `c(1, 2) = 2` and `c(0, 2) = 3`, the trees
  `{01, 02}`, `{01, 12}` and `{02, 12}` have probabilities `3/11`, `2/11` and `6/11`, from every
  starting vertex.
* On the same triangle with a loop `c(0, 0) = 5`, the walk at `0` stays there with probability
  `5/9`, and the trees have the same probabilities: a step at which the walk stays put does not
  change the first-entrance tree (`TauCeti.firstEntranceTree_comp`).

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §4.4.
-/

public section

open Finset MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability

namespace TauCeti.Examples.ElectricalNetworkAldousBroder

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime ElectricalNetworkRootedTreeChain
  ElectricalNetworkTransferCurrent

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-! ### Unit conductances -/

/-- **Cayley's trees.** On the complete graph on `n` vertices, every tree on the vertex type is the
first-entrance tree of the simple random walk with probability `1 / n ^ (n - 2)`. -/
theorem markovChainLaw_firstEntranceTree_complete (ν : Measure V) [IsProbabilityMeasure ν]
    {T : Finset (Sym2 V)} (hT : T ∈ (⊤ : SimpleGraph V).spanningTrees) :
    markovChainLaw ν (⊤ : SimpleGraph V).unitNetwork.walk {ω | firstEntranceTree ω = T} =
      ((Fintype.card V ^ (Fintype.card V - 2) : ℕ) : ENNReal)⁻¹ := by
  have := nonempty_of_isProbabilityMeasure ν
  rw [markovChainLaw_firstEntranceTree_unitNetwork hT ν, numSpanningTrees_top]

/-- On the unit triangle, each of the three spanning trees has probability `1/3`. -/
theorem markovChainLaw_firstEntranceTree_triangle (x : Fin 3)
    {T : Finset (Sym2 (Fin 3))} (hT : T ∈ (⊤ : SimpleGraph (Fin 3)).spanningTrees) :
    markovChainLaw (Measure.dirac x) (⊤ : SimpleGraph (Fin 3)).unitNetwork.walk
      {ω | firstEntranceTree ω = T} = 3⁻¹ := by
  simpa using markovChainLaw_firstEntranceTree_complete (Measure.dirac x) hT

/-! ### A weighted triangle -/

/-- The spanning trees of the triangle are the three pairs of edges: there are three spanning trees
by Cayley's formula, and each has two edges. -/
theorem spanningTrees_triangle :
    (⊤ : SimpleGraph (Fin 3)).spanningTrees =
      {{s(0, 1), s(0, 2)}, {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} := by
  have hpairs : (⊤ : SimpleGraph (Fin 3)).edgeFinset.powersetCard 2 =
      {{s(0, 1), s(0, 2)}, {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} := by decide
  rw [← hpairs]
  refine eq_of_subset_of_card_le (fun T hT => mem_powersetCard.2
    ⟨(mem_spanningTrees.1 hT).1, by simpa using card_add_one_of_mem_spanningTrees hT⟩) ?_
  rw [← numSpanningTrees_def, numSpanningTrees_top, hpairs]
  decide

/-- On the weighted triangle, from every starting vertex, the first-entrance tree is `{01, 02}`,
`{01, 12}` or `{02, 12}` with probability `3/11`, `2/11` or `6/11`: the weights of the three trees
are `1 · 3`, `1 · 2` and `3 · 2`. -/
theorem markovChainLaw_firstEntranceTree_weightedTriangle (x : Fin 3) :
    (markovChainLaw (Measure.dirac x) weightedTriangle.walk).real
        {ω | firstEntranceTree ω = {s(0, 1), s(0, 2)}} = 3 / 11 ∧
      (markovChainLaw (Measure.dirac x) weightedTriangle.walk).real
        {ω | firstEntranceTree ω = {s(0, 1), s(1, 2)}} = 2 / 11 ∧
      (markovChainLaw (Measure.dirac x) weightedTriangle.walk).real
        {ω | firstEntranceTree ω = {s(0, 2), s(1, 2)}} = 6 / 11 := by
  classical
  have hS : weightedTriangle.graph.spanningTrees =
      {{s(0, 1), s(0, 2)}, {s(0, 1), s(1, 2)}, {s(0, 2), s(1, 2)}} := by
    rw [← spanningTrees_triangle]
    ext; simp [subset_iff, graph_weightedTriangle]
  have hZ : ∑ T ∈ weightedTriangle.graph.spanningTrees,
      ∏ e ∈ T, weightedTriangle.edgeCond e = 11 := by
    rw [hS, sum_insert (by decide), sum_insert (by decide), sum_singleton,
      prod_pair (by decide), prod_pair (by decide), prod_pair (by decide)]
    norm_num [weightedTriangle_cond]
  simp only [measureReal_def, markovChainLaw_firstEntranceTree_eq _ weightedTriangle_preconnected]
  simp only [← measureReal_def]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [ust_real_singleton_of_mem _ (by rw [hS]; decide), hZ, prod_pair (by decide)]
    norm_num [weightedTriangle_cond]

/-! ### A loop -/

/-- On the weighted triangle with a loop of conductance `5` at `0`, the walk at `0` stays put with
probability `5/9`. -/
theorem walk_loopTriangle_zero : (loopTriangle.walk 0).real {0} = 5 / 9 := by
  have hw : loopTriangle.weight 0 = 9 := by
    rw [weight_eq_sum, Fin.sum_univ_three]
    norm_num [loopTriangle_cond]
  rw [measureReal_def, toReal_walk_apply_singleton _ (by rw [hw]; norm_num), hw]
  norm_num [loopTriangle_cond]

/-- **A loop does not change the law of the tree.** The random walks of the weighted triangle and of
the weighted triangle with a loop at `0`, from any two starting vertices, have the same law of the
first-entrance tree. So with the loop the trees `{01, 02}`, `{01, 12}` and `{02, 12}` have again the
probabilities `3/11`, `2/11` and `6/11` of `markovChainLaw_firstEntranceTree_weightedTriangle`. -/
theorem map_firstEntranceTree_loopTriangle (x y : Fin 3) :
    (markovChainLaw (Measure.dirac x) loopTriangle.walk).map firstEntranceTree =
      (markovChainLaw (Measure.dirac y) weightedTriangle.walk).map firstEntranceTree := by
  have hloop : loopTriangle.graph.Preconnected :=
    graph_preconnected_of_adj (by simp [loopTriangle_cond]) (by simp [loopTriangle_cond])
  rw [map_firstEntranceTree _ hloop, map_firstEntranceTree _ weightedTriangle_preconnected]
  refine ust_congr fun i j hij => ?_
  fin_cases i <;> fin_cases j <;> simp_all [loopTriangle_cond, weightedTriangle_cond]

end TauCeti.Examples.ElectricalNetworkAldousBroder
