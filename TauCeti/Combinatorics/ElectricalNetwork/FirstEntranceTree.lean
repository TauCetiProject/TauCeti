/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.RandomWalk
public import TauCeti.Combinatorics.SimpleGraph.FirstEntranceTree
public import TauCeti.Probability.MarkovChain.FiniteEntrance
public import TauCeti.Probability.MarkovChain.Reachability

/-!
# The first-entrance tree of the random walk

On a preconnected (for instance, connected) finite electrical network, the random walk visits every
vertex almost surely, and it moves only along the edges of the graph of the network. So the
first-entrance tree of its path, the set of the pairs `s(u, ω (τ_u - 1))` joining each vertex
`u ≠ ω 0` to the state just before the first visit to `u`, is almost surely a spanning tree of that
graph. This holds for every initial law of the walk.

This places the law of the first-entrance tree on the spanning trees, which is where the
Aldous–Broder theorem compares it with the weighted uniform spanning tree. Preconnectedness cannot
be dropped: on two vertices with no edge the walk never moves, and the graph has no spanning tree.

## Main results

* `TauCeti.ElectricalNetwork.ae_forall_exists_apply_eq`: on a preconnected network the walk visits
  every vertex almost surely.
* `TauCeti.ElectricalNetwork.ae_firstEntranceTree_mem_spanningTrees`: on a preconnected network the
  first-entrance tree of the walk is almost surely a spanning tree of the graph of the network.

## References

* R. Lyons and Y. Peres, *Probability on trees and networks*, Cambridge University Press, 2016,
  §4.4.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] (N : ElectricalNetwork V)

/-- **The walk covers the network.** On a preconnected network, in particular on a connected one,
the random walk, from any initial law, visits every vertex almost surely. -/
theorem ae_forall_exists_apply_eq [Finite V] (hN : N.graph.Preconnected) (ν : Measure V) :
    ∀ᵐ ω ∂markovChainLaw ν N.walk, ∀ u, ∃ n, ω n = u := by
  refine ae_all_iff.2 fun u => ?_
  filter_upwards [N.walk.ae_hittingAfter_ne_top_of_finite (measurableSet_singleton u)
    (fun x => (Kernel.reaches_def x u).1 (N.reaches_walk_of_reachable (hN x u)))
    ν] with ω hω
  simpa [Function.hittingAfter_eq_top_iff] using hω

/-- **The first-entrance tree of the walk is a spanning tree.** On a preconnected network, in
particular on a connected one, the first-entrance tree of the random walk, from any initial law, is
almost surely a spanning tree of the graph of the network. -/
theorem ae_firstEntranceTree_mem_spanningTrees [Fintype V] [DecidableEq V]
    [DecidableRel N.graph.Adj] (hN : N.graph.Preconnected) (ν : Measure V) :
    ∀ᵐ ω ∂markovChainLaw ν N.walk, firstEntranceTree ω ∈ N.graph.spanningTrees := by
  filter_upwards [N.ae_forall_exists_apply_eq hN ν, N.walk.ae_forall_apply_singleton_ne_zero ν]
    with ω hcover hstep
  exact firstEntranceTree_mem_spanningTrees N.graph hcover fun n hn =>
    N.adj_of_walk_apply_singleton_ne_zero hn (hstep n)

end TauCeti.ElectricalNetwork
