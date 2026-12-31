/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.Graph.Serre.Helly
import TauCeti.Combinatorics.Graph.Serre.OfSimpleGraph

/-!
# Helly's theorem for connected vertex sets of a simple tree

In a tree, finitely many sets of vertices that induce connected subgraphs and pairwise intersect
have a common vertex. For tree decompositions of graphs this says that every clique lies in a bag.

Helly's theorem for convex vertex sets of a tree in the sense of Serre is
`TauCeti.SerreGraph.IsTree.helly_theorem`. A simple graph is a tree exactly when its Serre graph
is (`SimpleGraph.isTree_toSerreGraph_iff`), and the convex sets of that Serre graph are the sets
that induce a preconnected subgraph (`SimpleGraph.IsTree.isConvex_toSerreGraph_iff`).

## Main results

* `SimpleGraph.IsTree.helly_theorem`: **Helly's theorem** for subtrees of a simple tree.

## References

* J.-P. Serre, *Trees*, Chapter I, §6.5.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- **Helly's theorem for subtrees.** In a tree, finitely many sets of vertices that induce
preconnected subgraphs and pairwise intersect have a common vertex. -/
theorem IsTree.helly_theorem (hG : G.IsTree) {ι : Type*} {F : ι → Set V} {s : Finset ι}
    (h_preconnected : ∀ i ∈ s, (G.induce (F i)).Preconnected)
    (h_inter : ∀ i ∈ s, ∀ j ∈ s, (F i ∩ F j).Nonempty) : (⋂ i ∈ s, F i).Nonempty :=
  (G.isTree_toSerreGraph_iff.2 hG).helly_theorem
    (fun i hi ↦ hG.isAcyclic.isConvex_toSerreGraph (h_preconnected i hi)) h_inter

end SimpleGraph
