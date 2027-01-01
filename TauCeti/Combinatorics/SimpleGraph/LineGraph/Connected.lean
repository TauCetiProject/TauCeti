/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Flap
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.LineGraph.Induce

/-!
# Connected sets of edges

A set of edges of a graph `G` is *connected* when it induces a connected subgraph of the line graph
of `G`. This file compares connected sets of edges with connected sets of vertices. The edges of a
connected set and their ends form a connected graph, so `m` connected edges have at most `m + 1`
ends. In the other direction, if a connected component of `G` without the edges in `Z` has an edge,
then a single `Z`-flap of the line graph contains an edge at each vertex of the component. In this
way a statement about separating the vertices of a line graph becomes one about separating a graph
by edges.

## Main results

* `SimpleGraph.connected_induce_fromEdgeSet_of_lineGraph`: the edges of a connected set of edges
  and their ends form a connected graph, and `SimpleGraph.connected_induce_biUnion_of_lineGraph`:
  the ends form a connected set of vertices.
* `SimpleGraph.ncard_biUnion_le_of_connected_induce_lineGraph`: a connected set of `m` edges has at
  most `m + 1` ends.
* `SimpleGraph.IsFlap.exists_mem_of_reachable_deleteEdges`: a `Z`-flap of the line graph
  that has an edge at `x` has an edge at every vertex reachable from `x` without the edges in `Z`.
-/

public section

open Set

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {S Z D : Set G.edgeSet}

/-- The edges of a connected set of edges, together with their ends, form a connected graph. -/
theorem connected_induce_fromEdgeSet_of_lineGraph (hS : (G.lineGraph.induce S).Connected) :
    ((fromEdgeSet (Subtype.val '' S)).induce (⋃ e ∈ S, ((e : Sym2 V) : Set V))).Connected := by
  set H := (fromEdgeSet (Subtype.val '' S)).induce (⋃ e ∈ S, ((e : Sym2 V) : Set V)) with hH
  have hmem {e : G.edgeSet} (he : e ∈ S) {v : V} (hv : v ∈ (e : Sym2 V)) :
      v ∈ ⋃ e ∈ S, ((e : Sym2 V) : Set V) := mem_biUnion he hv
  -- Two ends of the same edge are equal or adjacent.
  have hends {e : G.edgeSet} (he : e ∈ S) {u v : V} (hu : u ∈ (e : Sym2 V))
      (hv : v ∈ (e : Sym2 V)) : H.Reachable ⟨u, hmem he hu⟩ ⟨v, hmem he hv⟩ := by
    obtain rfl | huv := eq_or_ne u v
    · rfl
    · refine Adj.reachable ?_
      rw [hH, induce_adj, fromEdgeSet_adj]
      exact ⟨⟨e, he, (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩⟩, huv⟩
  obtain ⟨e₀, he₀⟩ := hS.nonempty
  have hu₀ := Sym2.out_fst_mem (e₀ : Sym2 V)
  refine connected_iff_exists_forall_reachable _ |>.mpr ⟨⟨_, hmem he₀ hu₀⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  obtain ⟨e, he, hve⟩ := mem_iUnion₂.mp hv
  refine (hS.preconnected ⟨e₀, he₀⟩ ⟨e, he⟩).imp_of_adj (p := fun f : S ↦
      ∀ v (hv : v ∈ (f.val : Sym2 V)), H.Reachable ⟨_, hmem he₀ hu₀⟩ ⟨v, hmem f.property hv⟩)
    (fun a b hab ha w hw ↦ ?_) (fun w hw ↦ hends he₀ hu₀ hw) v hve
  obtain ⟨-, x, hxa, hxb⟩ := lineGraph_adj_iff_exists.mp (induce_adj.mp hab)
  exact (ha x hxa).trans (hends b.property hxb hw)

/-- The ends of a connected set of edges form a connected set of vertices. -/
theorem connected_induce_biUnion_of_lineGraph (hS : (G.lineGraph.induce S).Connected) :
    (G.induce (⋃ e ∈ S, ((e : Sym2 V) : Set V))).Connected :=
  (connected_induce_fromEdgeSet_of_lineGraph hS).mono <| comap_monotone _ <|
    (fromEdgeSet_le _).mpr (sdiff_subset.trans (Subtype.coe_image_subset _ _))

/-- A connected set of `m` edges has at most `m + 1` ends. -/
theorem ncard_biUnion_le_of_connected_induce_lineGraph (hS : (G.lineGraph.induce S).Connected) :
    (⋃ e ∈ S, ((e : Sym2 V) : Set V)).ncard ≤ S.ncard + 1 := by
  have hsupp : (fromEdgeSet (Subtype.val '' S)).support ⊆ ⋃ e ∈ S, ((e : Sym2 V) : Set V) := by
    rintro v ⟨w, hvw⟩
    obtain ⟨⟨e, he, hevw⟩, -⟩ := (fromEdgeSet_adj _).mp hvw
    exact mem_biUnion he (by simp [hevw])
  have h := (connected_induce_fromEdgeSet_of_lineGraph hS).card_vert_le_card_edgeSet_add_one
  rwa [Nat.card_congr ((lineGraphInduceIso hsupp).trans (G.induceLineGraphIso S).symm).toEquiv,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h

/-- Let `D` be a `Z`-flap of the line graph of `G`, for a set `Z` of edges, and let `x` be an end of
an edge in `D`. Then every vertex `y` that is reachable from `x` without the edges in `Z` is an end
of an edge in `D`. -/
theorem IsFlap.exists_mem_of_reachable_deleteEdges (hD : G.lineGraph.IsFlap Z D) {x y : V}
    (hx : ∃ e ∈ D, x ∈ (e : Sym2 V)) (hxy : (G.deleteEdges (Subtype.val '' Z)).Reachable x y) :
    ∃ e ∈ D, y ∈ (e : Sym2 V) := by
  refine hxy.imp_of_adj (p := fun v ↦ ∃ e ∈ D, v ∈ (e : Sym2 V)) (fun a b hab ⟨e, he, hae⟩ ↦ ?_) hx
  obtain ⟨hab, habZ⟩ := deleteEdges_adj.mp hab
  refine ⟨⟨s(a, b), hab⟩, ?_, Sym2.mem_mk_right a b⟩
  -- The edge `ab` is the edge `e`, or adjacent to it in the line graph.
  obtain rfl | hne := eq_or_ne e ⟨s(a, b), hab⟩
  · exact he
  · exact hD.mem_of_adj he (lineGraph_adj_iff_exists.mpr ⟨hne, a, hae, Sym2.mem_mk_left a b⟩)
      fun h ↦ habZ ⟨_, h, rfl⟩

end SimpleGraph
