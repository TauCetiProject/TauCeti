/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.Convex.Basic
public import TauCeti.Combinatorics.Graph.Serre.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Serre.Helly
import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk

/-!
# Helly's theorem for connected vertex sets of a simple tree

In a tree, finitely many sets of vertices that induce connected subgraphs and pairwise intersect
have a common vertex. For tree decompositions of graphs this says that every clique lies in a bag.

Helly's theorem for convex vertex sets of a tree in the sense of Serre is
`TauCeti.SerreGraph.IsTree.helly_theorem`. A simple graph is a tree exactly when its Serre graph
is (`SimpleGraph.isTree_toSerreGraph_iff`), and the convex sets of that Serre graph are the sets
that induce a preconnected subgraph.

## Main results

* `SimpleGraph.IsAcyclic.isConvex_toSerreGraph`: in a forest, a set of vertices that induces a
  preconnected subgraph is convex in the Serre graph.
* `SimpleGraph.IsTree.isConvex_toSerreGraph_iff`: in a tree, these are all the convex sets.
* `SimpleGraph.IsTree.helly_theorem`: **Helly's theorem** for subtrees of a simple tree.

## References

* J.-P. Serre, *Trees*, Chapter I, §6.5.
-/

public section

open TauCeti TauCeti.SerreGraph

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- In a forest, a set of vertices that induces a preconnected subgraph is convex in the Serre
graph of the forest: it contains the vertices of every path between two of its members. -/
theorem IsAcyclic.isConvex_toSerreGraph (hG : G.IsAcyclic) {S : Set V}
    (hS : (G.induce S).Preconnected) : G.toSerreGraph.IsConvex S := by
  classical
  refine isConvex_iff.2 fun a ha b hb p hp e he ↦ ?_
  -- A walk from `a` to `b` inside `S` shortens to a path, which is the walk of `p`.
  obtain ⟨q, hq⟩ := reachable_induce_iff.1 (hS ⟨a, ha⟩ ⟨b, hb⟩)
  have hpath : (G.serrePathToWalk p).IsPath := by
    rwa [← hG.isReduced_toSerrePath_iff, toSerrePath_serrePathToWalk]
  have heq : G.serrePathToWalk p = q.bypass :=
    congrArg Subtype.val ((hG.subsingleton_path a b).elim ⟨_, hpath⟩ ⟨_, q.bypass_isPath⟩)
  rw [← darts_serrePathToWalk, heq] at he
  exact hq _ (q.support_bypass_subset_support (Walk.dart_fst_mem_support_of_mem_darts _ he))

/-- In a tree, the convex sets of the Serre graph are the sets of vertices that induce a
preconnected subgraph. -/
theorem IsTree.isConvex_toSerreGraph_iff (hG : G.IsTree) {S : Set V} :
    G.toSerreGraph.IsConvex S ↔ (G.induce S).Preconnected := by
  refine ⟨fun hS a b ↦ ?_, hG.isAcyclic.isConvex_toSerreGraph⟩
  obtain ⟨p, hp, -⟩ := hG.existsUnique_path a b
  refine reachable_induce_iff.2 ⟨p, fun v hv ↦ ?_⟩
  rw [← p.map_fst_darts_append, List.mem_append, List.mem_map, List.mem_singleton] at hv
  obtain ⟨d, hd, rfl⟩ | rfl := hv
  · exact hS.src_mem a.property b.property hp.isTrail.isReduced_toSerrePath (by simpa using hd)
  · exact b.property

/-- **Helly's theorem for subtrees.** In a tree, finitely many sets of vertices that induce
preconnected subgraphs and pairwise intersect have a common vertex. -/
theorem IsTree.helly_theorem (hG : G.IsTree) {ι : Type*} {F : ι → Set V} {s : Finset ι}
    (h_preconnected : ∀ i ∈ s, (G.induce (F i)).Preconnected)
    (h_inter : ∀ i ∈ s, ∀ j ∈ s, (F i ∩ F j).Nonempty) : (⋂ i ∈ s, F i).Nonempty :=
  (G.isTree_toSerreGraph_iff.2 hG).helly_theorem
    (fun i hi ↦ hG.isAcyclic.isConvex_toSerreGraph (h_preconnected i hi)) h_inter

end SimpleGraph
