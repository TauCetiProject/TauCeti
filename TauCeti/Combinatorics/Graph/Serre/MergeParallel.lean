/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Serre.OfEnds
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
import TauCeti.Algebra.BigOperators.Finset.Fiber.Transversal
import TauCeti.Combinatorics.Graph.Serre.OfSimpleGraph

/-!
# Spanning trees of a multigraph after merging parallel edges

Let `src tgt : E → V` be the two ends of the edges of a multigraph, whose Serre graph is
`SerreGraph.ofEnds src tgt`. Merging parallel edges and dropping loops leaves a simple graph on `V`.
A spanning tree of the multigraph contains no loop and at most one edge from each class of parallel
edges, so it lies over a spanning tree of the simple graph. Conversely, choosing one edge of the
multigraph over each edge of a spanning tree of the simple graph gives a spanning tree of the
multigraph.

Give each edge `e` a weight `w e`, and give an edge of the simple graph the total weight of the
parallel edges over it. Then the two graphs have the same total weight of spanning trees, the weight
of a tree being the product of the weights of its edges. For `w = 1` this counts the spanning trees
of a multigraph through the simple graph weighted by the edge multiplicities. In this way the
matrix-tree theorem for weighted simple graphs, and the theory of electrical networks, in which
parallel conductances add up, also count spanning trees of multigraphs.

## Main definitions

* `TauCeti.SerreGraph.SpanningTree.ofEndsEdges`: the edges `e : E` in a spanning tree of
  `ofEnds src tgt`.

## Main results

* `TauCeti.SerreGraph.exists_ofEndsEdges_eq_iff`: the sets of edges which are spanning trees.
* `TauCeti.SerreGraph.sum_prod_ofEndsEdges_image_eq`: the total weight of the spanning trees lying
  over a given spanning tree of the simple graph.
* `TauCeti.SerreGraph.sum_prod_ofEndsEdges`: merging parallel edges preserves the total weight of
  the spanning trees.
* `TauCeti.SerreGraph.card_spanningTree_ofEnds`: the number of spanning trees of a multigraph,
  through the multiplicities of its edges.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.
* R. B. Bapat, *Graphs and Matrices*, 2nd ed., Springer, 2014, Chapter 4, for spanning trees counted
  with weights.
-/

public section

open Finset SimpleGraph

namespace TauCeti.SerreGraph

universe u v

variable {V : Type u} {E : Type v} {src tgt : E → V}

/-- Both darts along each edge in `S` form a tree exactly when `S` has no loop and no two parallel
edges and its pairs of ends form a tree. -/
private theorem isTree_restrict_ofEnds_iff (S : Set E)
    (hS : ∀ d ∈ {d : E × Bool | d.1 ∈ S}, (ofEnds src tgt).rev d ∈ {d : E × Bool | d.1 ∈ S}) :
    ((ofEnds src tgt).restrict {d | d.1 ∈ S} hS).IsTree ↔ (∀ e ∈ S, src e ≠ tgt e) ∧
      S.InjOn (fun e => s(src e, tgt e)) ∧
      (fromEdgeSet ((fun e => s(src e, tgt e)) '' S)).IsTree := by
  rw [isTree_iff_isTree_supportGraph_univ]
  -- `restrict` and `ofEnds` are abbreviations, so `simp` reduces their sources without a lemma.
  simp only [restrict_tgt]
  -- The two darts along an edge join its ends, in one direction or the other.
  have hends (d : E × Bool) :
      s((ofEnds src tgt).src d, (ofEnds src tgt).tgt d) = s(src d.1, tgt d.1) := by
    obtain ⟨e, _ | _⟩ := d <;> simp [Sym2.eq_swap]
  have hloop : (∀ d : ((ofEnds src tgt).restrict {d | d.1 ∈ S} hS).E,
      (ofEnds src tgt).src d.val ≠ (ofEnds src tgt).tgt d.val) ↔ ∀ e ∈ S, src e ≠ tgt e := by
    refine ⟨fun h e he => by simpa using h ⟨(e, true), he⟩, fun h d => ?_⟩
    obtain ⟨⟨e, _ | _⟩, he⟩ := d
    · simpa using (h e he).symm
    · simpa using h e he
  rw [hloop]
  refine and_congr_right fun hne => and_congr ⟨fun h e he f hf hef => ?_,
    fun h d d' hs ht => ?_⟩ (iff_of_eq (congrArg _ ?_))
  · rcases Sym2.eq_iff.1 hef with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact congrArg (·.val.1) (h ⟨(e, true), he⟩ ⟨(f, true), hf⟩ (by simpa using h₁)
        (by simpa using h₂))
    · exact congrArg (·.val.1) (h ⟨(e, true), he⟩ ⟨(f, false), hf⟩ (by simpa using h₁)
        (by simpa using h₂))
  · have hd : d.val.1 = d'.val.1 := h d.property d'.property <| by
      simp only [← hends]
      rw [hs, ht]
    -- Two darts along one edge which is not a loop have different sources unless they are equal.
    obtain ⟨⟨e, b⟩, he⟩ := d
    obtain ⟨⟨f, b'⟩, hf⟩ := d'
    obtain rfl : e = f := hd
    cases b <;> cases b'
    · rfl
    · exact absurd (by simpa using hs.symm) (hne e he)
    · exact absurd (by simpa using hs) (hne e he)
    · rfl
  · rw [← fromEdgeSet_edgeSet (supportGraph _ _), supportGraph_edgeSet_of_src_ne_tgt _ _
      fun d _ => by simpa only [restrict_src, restrict_tgt] using hloop.2 hne d]
    simp only [restrict_tgt, hends]
    congr 1
    ext p
    exact ⟨fun ⟨d, _, hp⟩ => ⟨d.val.1, d.property, hp⟩,
      fun ⟨e, he, hp⟩ => ⟨⟨(e, true), he⟩, Set.mem_univ _, hp⟩⟩

namespace SpanningTree

open Classical in
/-- The edges in a spanning tree of the multigraph with ends `src tgt : E → V`. -/
noncomputable def ofEndsEdges [Fintype E] (T : (ofEnds src tgt).SpanningTree) : Finset E :=
  {e | (e, true) ∈ T.darts}

variable [Fintype E]

/-- An edge lies in a spanning tree when the dart running forward along it does. -/
theorem mem_ofEndsEdges {T : (ofEnds src tgt).SpanningTree} {e : E} :
    e ∈ T.ofEndsEdges ↔ (e, true) ∈ T.darts := by
  simp [ofEndsEdges]

/-- A dart lies in a spanning tree exactly when its edge does, in whichever direction it runs. -/
@[simp]
theorem mem_darts_iff_mem_ofEndsEdges {T : (ofEnds src tgt).SpanningTree} {d : E × Bool} :
    d ∈ T.darts ↔ d.1 ∈ T.ofEndsEdges := by
  obtain ⟨e, _ | _⟩ := d
  · exact ⟨fun h => mem_ofEndsEdges.2 (by simpa using T.rev_mem _ h),
      fun h => by simpa using T.rev_mem _ (mem_ofEndsEdges.1 h)⟩
  · exact mem_ofEndsEdges.symm

/-- A spanning tree is determined by its edges. -/
theorem ofEndsEdges_injective :
    Function.Injective (ofEndsEdges : (ofEnds src tgt).SpanningTree → Finset E) := fun T T' h =>
  SpanningTree.ext <| Set.ext fun d => by
    rw [mem_darts_iff_mem_ofEndsEdges, mem_darts_iff_mem_ofEndsEdges, h]

end SpanningTree

variable [Fintype E]

/-- A set `S` of edges of a multigraph is a spanning tree exactly when it contains no loop and no
two parallel edges and the pairs of ends of its edges form a tree on all vertices. -/
theorem exists_ofEndsEdges_eq_iff {S : Finset E} :
    (∃ T : (ofEnds src tgt).SpanningTree, T.ofEndsEdges = S) ↔ (∀ e ∈ S, src e ≠ tgt e) ∧
      Set.InjOn (fun e => s(src e, tgt e)) (S : Set E) ∧
      (fromEdgeSet ((fun e => s(src e, tgt e)) '' (S : Set E))).IsTree := by
  have hS : ∀ d ∈ {d : E × Bool | d.1 ∈ (S : Set E)},
      (ofEnds src tgt).rev d ∈ {d : E × Bool | d.1 ∈ (S : Set E)} := by simp
  refine Iff.trans ?_ (isTree_restrict_ofEnds_iff (S : Set E) hS)
  refine ⟨fun ⟨T, hT⟩ => ?_, fun h => ⟨⟨_, hS, h⟩, ?_⟩⟩
  · have hd : T.darts = {d : E × Bool | d.1 ∈ (S : Set E)} := by
      ext d
      rw [SpanningTree.mem_darts_iff_mem_ofEndsEdges, hT, Set.mem_ofPred_eq, mem_coe]
    simpa only [hd] using T.isTree
  · ext e
    simp [SpanningTree.mem_ofEndsEdges]

variable [DecidableEq V]

section Weight

variable {R : Type*} [CommSemiring R] [Fintype (ofEnds src tgt).SpanningTree] (w : E → R)

/-- **The spanning trees of a multigraph over a tree of pairs of ends.** Let `F` be a set of pairs
of distinct vertices which form a tree on all vertices. The total weight of the spanning trees of
the multigraph whose edges have the pairs in `F` as ends is the product over `F` of the total weight
of the edges joining each pair. -/
theorem sum_prod_ofEndsEdges_image_eq {F : Finset (Sym2 V)}
    (hF : (fromEdgeSet (F : Set (Sym2 V))).IsTree) (hd : ∀ p ∈ F, ¬p.IsDiag) :
    ∑ T : (ofEnds src tgt).SpanningTree with T.ofEndsEdges.image (fun e => s(src e, tgt e)) = F,
        ∏ e ∈ T.ofEndsEdges, w e =
      forestWeight (fun p => ∑ e with s(src e, tgt e) = p, w e) F := by
  classical
  rw [forestWeight_def, prod_sum_filter_eq_sum_powerset_bijOn]
  refine sum_nbij SpanningTree.ofEndsEdges (fun T hT => ?_)
    SpanningTree.ofEndsEdges_injective.injOn (fun S hS => ?_) fun _ _ => rfl
  · rw [mem_filter_univ] at hT
    refine mem_filter.2 ⟨mem_powerset.2 (subset_univ _), ?_⟩
    rw [← hT, coe_image]
    exact (exists_ofEndsEdges_eq_iff.1 ⟨T, rfl⟩).2.1.bijOn_image
  · have hS' := (mem_filter.1 hS).2
    have himage : S.image (fun e => s(src e, tgt e)) = F := coe_injective (by
      rw [coe_image, hS'.image_eq])
    obtain ⟨T, rfl⟩ := exists_ofEndsEdges_eq_iff.2 ⟨fun e he h => hd _ (hS'.mapsTo he) h,
      hS'.injOn, by rwa [hS'.image_eq]⟩
    exact ⟨T, by simpa using himage, rfl⟩

/-- **Merging parallel edges.** Let `G` be a simple graph containing the pair of ends of every edge
of the multigraph that is not a loop. The total weight of the spanning trees of the multigraph,
with edge weights `w`, is the total weight of the spanning trees of `G`, where an edge of `G` has
the total weight of the parallel edges over it. Edges of `G` over which there is none have weight
`0`. -/
theorem sum_prod_ofEndsEdges {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : ∀ e, src e ≠ tgt e → G.Adj (src e) (tgt e)) :
    ∑ T : (ofEnds src tgt).SpanningTree, ∏ e ∈ T.ofEndsEdges, w e =
      ∑ F ∈ G.spanningTrees, forestWeight (fun p => ∑ e with s(src e, tgt e) = p, w e) F := by
  rw [← sum_fiberwise_of_maps_to (t := G.spanningTrees)
    (g := fun T => T.ofEndsEdges.image fun e => s(src e, tgt e)) fun T _ => ?_]
  · refine sum_congr rfl fun F hF => sum_prod_ofEndsEdges_image_eq w (mem_spanningTrees.1 hF).2
      fun p hp => ?_
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.1 ((mem_spanningTrees.1 hF).1 hp))
  · obtain ⟨hloop, -, htree⟩ := exists_ofEndsEdges_eq_iff.1 ⟨T, rfl⟩
    rw [mem_spanningTrees, coe_image]
    refine ⟨fun p hp => ?_, htree⟩
    obtain ⟨e, he, rfl⟩ := mem_image.1 hp
    exact mem_edgeFinset.2 (hG e (hloop e he))

end Weight

/-- **Counting the spanning trees of a multigraph.** Let `G` be a simple graph containing the pair
of ends of every edge of the multigraph that is not a loop. The number of spanning trees of the
multigraph is the sum over the spanning trees of `G` of the products of the multiplicities of their
edges. -/
theorem card_spanningTree_ofEnds {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : ∀ e, src e ≠ tgt e → G.Adj (src e) (tgt e)) :
    Nat.card (ofEnds src tgt).SpanningTree =
      ∑ F ∈ G.spanningTrees, ∏ p ∈ F, #{e | s(src e, tgt e) = p} := by
  have := Fintype.ofFinite (ofEnds src tgt).SpanningTree
  simpa [forestWeight_def] using
    sum_prod_ofEndsEdges (src := src) (tgt := tgt) (fun _ => (1 : ℕ)) hG

end TauCeti.SerreGraph
