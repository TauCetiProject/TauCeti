/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flap
public import TauCeti.Combinatorics.SimpleGraph.TreeDecomposition.Treewidth
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Combinatorics.SimpleGraph.Acyclic.Centroid
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.LineGraph.Clique

/-!
# Balanced separators from tree decompositions

Give the vertices of a graph `G` nonnegative weights with total `W`. A set of vertices or edges is a
balanced separator when deleting it leaves only components of weight at most `W / 2`. All
decomposition trees in this file are finite.

A tree decomposition of `G` over a finite tree has a bag that is a balanced separator. Hence a graph
of treewidth at most `k` has a balanced separator of at most `k + 1` vertices.

Edges are separated through the line graph of `G`, whose vertices are the edges of `G`. If no
vertex has weight more than `W / 2`, then a tree decomposition of the line graph over a finite tree
has a bag whose edges form a balanced separator. So, for such weights, small balanced sets of edges
exist when the line graph has small treewidth. The condition on the weights is needed in both
results on edges, since deleting edges keeps every vertex.

All weights of sets, including the total `W`, are sums `∑ᶠ`, which are `0` by convention when
infinitely many terms are nonzero, even if the series converges. This matters only for the results
on edges: there `G` has finitely many edges, but it may have infinitely many isolated vertices. The
condition that no vertex has weight more than `W / 2` then forces all but finitely many weights to
be `0`. In the results on vertices, `G` is finite.

In both cases every vertex `v` of `G` is assigned a node of the tree: one whose bag contains `v`, or
one whose bag contains all edges at `v`, which form a clique of the line graph. The bag is that of
an anchored centroid of the tree for this assignment
(`SimpleGraph.IsTree.exists_forall_isFlap_singleton_finsum_preimage_le_half`).

## Main results

* `SimpleGraph.TreeDecomposition.exists_forall_isFlap_bag_finsum_le_half`: some bag of a tree
  decomposition of `G` over a finite tree is a balanced separator.
* `SimpleGraph.HasTreewidthLE.exists_forall_isFlap_finsum_le_half`: a graph of treewidth at most `k`
  has a balanced separator of at most `k + 1` vertices.
* `SimpleGraph.TreeDecomposition.exists_forall_connectedComponent_deleteEdges_finsum_le_half`: if
  every vertex has weight at most `W / 2`, some bag of a tree decomposition of the line graph of `G`
  over a finite tree is a balanced set of edges.
* `SimpleGraph.HasTreewidthLE.exists_forall_connectedComponent_deleteEdges_finsum_le_half`: if
  every vertex has weight at most `W / 2` and the line graph of `G` has treewidth at most `k`, then
  `G` has a balanced separator of at most `k + 1` edges.

## References

* G. Joret, W. Lochet and M. T. Seweryn, *Edge separators for graphs excluding a minor*,
  Electron. J. Combin. 30 (2023), no. 4, Paper 4.12, <https://doi.org/10.37236/11744>, proof of
  Theorem 1.
-/

public section

open Function Set

namespace SimpleGraph

variable {V ι : Type*} {G : SimpleGraph V} {w : V → ℝ} {k : ℕ}

/-- **Balanced bags.** For every nonnegative weight on the vertices of a graph, a tree decomposition
over a finite tree has a bag such that every component of the graph without this bag has at most
half of the total weight. -/
theorem TreeDecomposition.exists_forall_isFlap_bag_finsum_le_half [Finite ι]
    (D : G.TreeDecomposition ι) (hw : 0 ≤ w) :
    ∃ i, ∀ C, G.IsFlap (D.bag i) C → ∑ᶠ v ∈ C, w v ≤ (∑ᶠ v, w v) / 2 := by
  have := D.finite
  choose u hu using D.exists_mem_bag
  obtain ⟨i, hi⟩ := D.isTree_tree.exists_forall_isFlap_singleton_finsum_preimage_le_half u w
  refine ⟨i, fun C hC ↦ ?_⟩
  -- The nodes whose bags meet `C` lie in one component of the tree without `i`.
  obtain ⟨T, hT, hCT⟩ := exists_isFlap_superset (X := {i})
    (D.connected_induce_setOf_exists_mem_bag hC.connected) <| disjoint_singleton_left.mpr
      fun ⟨_, hv, hvi⟩ ↦ hC.disjoint.notMem_of_mem_left hvi hv
  exact (TauCeti.finsum_mem_le_finsum_mem_of_subset (s := C) (t := u ⁻¹' T)
    (fun v hv ↦ hCT ⟨v, hv, hu v⟩) (toFinite _) fun v _ ↦ hw v).trans (hi T hT)

/-- For every nonnegative weight on the vertices of a graph of treewidth at most `k`, there is a set
of at most `k + 1` vertices such that every component of the graph without these vertices has at
most half of the total weight. -/
theorem HasTreewidthLE.exists_forall_isFlap_finsum_le_half (h : G.HasTreewidthLE k) (hw : 0 ≤ w) :
    ∃ X : Finset V, X.card ≤ k + 1 ∧
      ∀ C, G.IsFlap X C → ∑ᶠ v ∈ C, w v ≤ (∑ᶠ v, w v) / 2 := by
  obtain ⟨n, D, hD⟩ := hasTreewidthLE_iff.mp h
  obtain ⟨i, hi⟩ := D.exists_forall_isFlap_bag_finsum_le_half hw
  exact ⟨D.bag i, hD i, hi⟩

/-- **Balanced bags of the line graph.** Let the vertices of a graph `G` have nonnegative weights,
none of them more than half of the total. A tree decomposition of the line graph of `G` over a
finite tree has a bag such that every component of `G` without the edges in this bag has at most
half of the total weight.

The total weight is a sum `∑ᶠ`, which is `0` by convention when infinitely many weights are nonzero.
So if `G` has infinitely many vertices, the condition `hw'` on the weights forces all but finitely
many of them to be `0`. -/
theorem TreeDecomposition.exists_forall_connectedComponent_deleteEdges_finsum_le_half [Finite ι]
    (D : G.lineGraph.TreeDecomposition ι) (hw : 0 ≤ w) (hw' : ∀ v, w v ≤ (∑ᶠ v, w v) / 2) :
    ∃ i, ∀ C : (G.deleteEdges (Subtype.val '' (D.bag i : Set G.edgeSet))).ConnectedComponent,
      ∑ᶠ v ∈ C.supp, w v ≤ (∑ᶠ v, w v) / 2 := by
  have := D.finite
  -- If infinitely many weights were nonzero, the total would be `0` by convention, and so would
  -- every weight.
  have hfin : HasFiniteSupport w := by
    by_contra h
    rw [finsum_of_infinite_support h, zero_div] at hw'
    exact h (by simp [show w = 0 from le_antisymm hw' hw, HasFiniteSupport])
  -- The edges at a vertex `v` form a clique of the line graph, so they lie in the bag of a node
  -- `u v`.
  choose u hu using fun v ↦ D.exists_subset_bag_of_isClique
    (s := (toFinite (G.incidenceSetEdges v)).toFinset) (by simp)
  replace hu {v : V} {e : G.edgeSet} (he : v ∈ (e : Sym2 V)) : e ∈ D.bag (u v) :=
    hu v (by simpa using he)
  obtain ⟨i, hi⟩ := D.isTree_tree.exists_forall_isFlap_singleton_finsum_preimage_le_half u w
  refine ⟨i, ConnectedComponent.ind fun x ↦ ?_⟩
  -- It suffices to bound a set that contains `x` and is closed under the edges that remain.
  suffices ∃ S : Set V, x ∈ S ∧ ∑ᶠ v ∈ S, w v ≤ (∑ᶠ v, w v) / 2 ∧
      ∀ ⦃a b⦄ (hab : G.Adj a b), ⟨s(a, b), hab⟩ ∉ D.bag i → a ∈ S → b ∈ S by
    obtain ⟨S, hxS, hS, hadj⟩ := this
    refine (TauCeti.finsum_mem_le_finsum_mem_of_subset (fun v hv ↦ ?_) (hfin.inter_of_right _)
      fun v _ ↦ hw v).trans hS
    refine (ConnectedComponent.mem_supp_connectedComponentMk_iff.mp hv).imp_of_adj
      (p := (· ∈ S)) (fun a b hab ↦ ?_) hxS
    obtain ⟨hab, he⟩ := deleteEdges_adj.mp hab
    exact hadj hab fun h ↦ he ⟨_, h, rfl⟩
  by_cases hx : ∃ e : G.edgeSet, x ∈ (e : Sym2 V) ∧ e ∉ D.bag i
  · -- The nodes whose bags contain a given remaining edge lie in one component of the tree without
    -- `i`. Following the edges, this component is the same for all vertices reached from `x`.
    obtain ⟨e, hxe, he⟩ := hx
    obtain ⟨T, hT, heT⟩ := exists_isFlap_superset (X := {i}) (D.connected_induce_setOf_mem_bag e)
      (disjoint_singleton_left.mpr he)
    refine ⟨u ⁻¹' T, heT (hu hxe), hi T hT, fun a b hab he ha ↦ ?_⟩
    exact hT.subset_of_connected (D.connected_induce_setOf_mem_bag ⟨_, hab⟩)
      (disjoint_singleton_left.mpr he) ⟨u a, ha, hu (Sym2.mem_mk_left a b)⟩
      (hu (Sym2.mem_mk_right a b))
  · -- All edges at `x` are deleted.
    push Not at hx
    refine ⟨{x}, rfl, by simpa using hw' x, ?_⟩
    rintro _ b hab he rfl
    exact (he (hx _ (Sym2.mem_mk_left _ b))).elim

/-- Let the vertices of a graph `G` have nonnegative weights, none of them more than half of the
total. If the line graph of `G` has treewidth at most `k`, then there is a set of at most `k + 1`
edges such that every component of `G` without these edges has at most half of the total weight.

The total weight is a sum `∑ᶠ`, which is `0` by convention when infinitely many weights are nonzero.
So if `G` has infinitely many vertices, the condition `hw'` on the weights forces all but finitely
many of them to be `0`. -/
theorem HasTreewidthLE.exists_forall_connectedComponent_deleteEdges_finsum_le_half
    (h : G.lineGraph.HasTreewidthLE k) (hw : 0 ≤ w) (hw' : ∀ v, w v ≤ (∑ᶠ v, w v) / 2) :
    ∃ F : Finset (Sym2 V), (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ F.card ≤ k + 1 ∧
      ∀ C : (G.deleteEdges F).ConnectedComponent, ∑ᶠ v ∈ C.supp, w v ≤ (∑ᶠ v, w v) / 2 := by
  obtain ⟨n, D, hD⟩ := hasTreewidthLE_iff.mp h
  obtain ⟨i, hi⟩ := D.exists_forall_connectedComponent_deleteEdges_finsum_le_half hw hw'
  exact ⟨(D.bag i).map (.subtype _), by simp, by simpa using hD i, by rwa [Finset.coe_map]⟩

end SimpleGraph
