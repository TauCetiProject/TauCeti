/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Connectivity.VertexConnectivity
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation

/-!
# Preservation of vertex connectivity in multigraphs

This file records how vertex connectivity of a multigraph behaves under deleting vertices and
adjoining a vertex, the multigraph forms of the simple-graph statements in
`TauCeti.Combinatorics.SimpleGraph.Connectivity.Preservation`. Vertex connectivity of a multigraph
is that of its simplification, so loops and parallel edges play no role; deletion is Mathlib's
native `Graph.deleteVerts`, and only the deleted points that are actual vertices count.

* Deleting at most `m` actual vertices from an `(m + l)`-vertex-connected multigraph leaves an
  `l`-vertex-connected multigraph. Equivalently, deleting at most `m ≤ k` actual vertices from a
  `k`-vertex-connected multigraph leaves a `(k - m)`-vertex-connected one; in particular, deleting
  one vertex lowers the connectivity threshold by at most one.
* **Expansion lemma.** If deleting a vertex `x` leaves a `k`-vertex-connected multigraph and `x` is
  adjacent to at least `k` vertices other than itself, then the multigraph is
  `k`-vertex-connected. A loop at `x` does not count towards these neighbours.

Adding edges on the same actual vertices preserves vertex connectivity
(`Graph.IsVertexConnected.mono`). None of these statements needs finiteness of the actual vertex
or edge sets.

## Main results

* `Graph.IsVertexReachable.deleteVerts`: two vertices outside `X` that are
  `(m + l)`-vertex-reachable stay `l`-vertex-reachable after deleting `X`, when `X` contains at
  most `m` actual vertices.
* `Graph.IsVertexConnected.deleteVerts`: deleting a set containing at most `m` actual vertices from
  an `(m + l)`-vertex-connected multigraph leaves an `l`-vertex-connected multigraph.
* `Graph.IsVertexConnected.deleteVerts_of_encard_le`: the same with threshold `k - m` for
  `m ≤ k`, and `Graph.IsVertexConnected.deleteVerts_singleton` for a single vertex.
* `Graph.isVertexConnected_of_deleteVerts_singleton`: the expansion lemma.

## References

* D. B. West, *Introduction to Graph Theory*, 2nd ed., Prentice Hall, 2001, Section 4.2 (the
  expansion lemma).
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics 173, Springer, 2017,
  Section 1.4.
-/

public section

open Set Set.Notation

universe u v

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β} {X : Set α} {k l m : ℕ}

/-! ### Deleting vertices -/

/-- Two vertices that remain after deleting `X` and were `(m + l)`-vertex-reachable before remain
`l`-vertex-reachable after deleting `X`, provided `X` contains at most `m` actual vertices. Points
of `X` outside the actual vertex set do not count. -/
theorem IsVertexReachable.deleteVerts {s t : V(G.deleteVerts X)}
    (h : G.IsVertexReachable (m + l) ⟨s, deleteVerts_le.vertexSet_mono s.property⟩
      ⟨t, deleteVerts_le.vertexSet_mono t.property⟩)
    (hX : (V(G) ∩ X).encard ≤ m) : (G.deleteVerts X).IsVertexReachable l s t := by
  -- The actual vertices in `X` form the set `V(G) ↓∩ X` of `V(G)`, of the same size.
  rw [← Subtype.image_preimage_coe, Subtype.val_injective.encard_image] at hX
  have hs : (s : α) ∈ V(G) \ X := vertexSet_deleteVerts G X ▸ s.property
  have ht : (t : α) ∈ V(G) \ X := vertexSet_deleteVerts G X ▸ t.property
  -- Pass to the simplification, where deleting `X` is inducing on the complement of `V(G) ↓∩ X`,
  -- which is by definition the set `{v | ↑v ∉ X}` of `Graph.toSimpleGraphDeleteVertsIso`.
  have hst : (G.toSimpleGraph.induce {v : V(G) | (v : α) ∉ X}).IsVertexReachable l
      ⟨⟨s, hs.1⟩, hs.2⟩ ⟨⟨t, ht.1⟩, ht.2⟩ :=
    SimpleGraph.IsVertexReachable.induce_compl (finite_of_encard_le_coe hX) hs.2 ht.2
      (SimpleGraph.IsVertexReachable.anti (by push_cast; gcongr) h)
  have hιs : G.toSimpleGraphDeleteVertsIso X s = ⟨⟨s, hs.1⟩, hs.2⟩ :=
    Subtype.ext (Subtype.ext (G.coe_toSimpleGraphDeleteVertsIso_apply X s))
  have hιt : G.toSimpleGraphDeleteVertsIso X t = ⟨⟨t, ht.1⟩, ht.2⟩ :=
    Subtype.ext (Subtype.ext (G.coe_toSimpleGraphDeleteVertsIso_apply X t))
  rw [← hιs, ← hιt] at hst
  exact ((G.toSimpleGraphDeleteVertsIso X).isVertexReachable_iff s t).1 hst

/-- Deleting a set `X` containing at most `m` actual vertices from an `(m + l)`-vertex-connected
multigraph leaves an `l`-vertex-connected multigraph. -/
theorem IsVertexConnected.deleteVerts (h : G.IsVertexConnected (m + l))
    (hX : (V(G) ∩ X).encard ≤ m) : (G.deleteVerts X).IsVertexConnected l := by
  rw [← Subtype.image_preimage_coe, Subtype.val_injective.encard_image] at hX
  -- Pass to the simplification, where deleting `X` is inducing on the complement of `V(G) ↓∩ X`,
  -- which is by definition the set `{v | ↑v ∉ X}` of `Graph.toSimpleGraphDeleteVertsIso`.
  exact (G.toSimpleGraphDeleteVertsIso X).isVertexConnected_iff.1 <|
    SimpleGraph.IsVertexConnected.induce_compl (finite_of_encard_le_coe hX) <|
      SimpleGraph.IsVertexConnected.anti (by push_cast; gcongr) h

/-- Deleting a set `X` containing at most `m ≤ k` actual vertices from a `k`-vertex-connected
multigraph leaves a `(k - m)`-vertex-connected multigraph. -/
theorem IsVertexConnected.deleteVerts_of_encard_le (h : G.IsVertexConnected k)
    (hX : (V(G) ∩ X).encard ≤ m) (hmk : m ≤ k) :
    (G.deleteVerts X).IsVertexConnected (k - m) :=
  IsVertexConnected.deleteVerts (by rwa [Nat.add_sub_cancel' hmk]) hX

/-- Deleting one vertex from a `(k + 1)`-vertex-connected multigraph leaves a
`k`-vertex-connected multigraph. -/
theorem IsVertexConnected.deleteVerts_singleton (h : G.IsVertexConnected (k + 1)) (x : α) :
    (G.deleteVerts {x}).IsVertexConnected k :=
  IsVertexConnected.deleteVerts (by rwa [add_comm]) <| by
    grw [inter_subset_right, encard_singleton, Nat.cast_one]

/-! ### Adjoining a vertex -/

/-- **Expansion lemma.** If deleting a vertex `x` leaves a `k`-vertex-connected multigraph and `x`
is adjacent to at least `k` vertices other than itself, then the multigraph is
`k`-vertex-connected. This is the statement that adjoining a new vertex adjacent to at least `k`
vertices of a `k`-vertex-connected multigraph gives a `k`-vertex-connected multigraph, where the
original multigraph is `G.deleteVerts {x}`. -/
theorem isVertexConnected_of_deleteVerts_singleton {x : α}
    (h : (G.deleteVerts {x}).IsVertexConnected k)
    (hx : (k : ℕ∞) ≤ {y | y ≠ x ∧ G.Adj x y}.encard) : G.IsVertexConnected k := by
  by_cases hxV : x ∈ V(G)
  swap
  · -- Deleting a point that is not an actual vertex changes nothing.
    rwa [← deleteVerts_inter_vertexSet, inter_singleton_eq_empty.2 hxV, deleteVerts_empty] at h
  -- Pass to the simplification, where the neighbours of `x` are those other than `x` itself.
  let x' : V(G) := ⟨x, hxV⟩
  have hset : {v : V(G) | (v : α) ∉ ({x} : Set α)} = {x'}ᶜ := by
    ext v
    simp [x', Subtype.ext_iff]
  have hN : Subtype.val '' G.toSimpleGraph.neighborSet x' = {y | y ≠ x ∧ G.Adj x y} := by
    ext y
    simp only [mem_image, SimpleGraph.mem_neighborSet, toSimpleGraph_adj, mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨hne, hadj⟩, rfl⟩
      exact ⟨fun h ↦ hne (Subtype.ext h.symm), hadj⟩
    · rintro ⟨hne, hadj⟩
      exact ⟨⟨y, hadj.right_mem⟩, ⟨fun h ↦ hne (congrArg Subtype.val h).symm, hadj⟩, rfl⟩
  refine SimpleGraph.isVertexConnected_of_induce_compl_singleton (x := x') ?_ ?_
  · exact hset ▸ (G.toSimpleGraphDeleteVertsIso {x}).isVertexConnected_iff.2 h
  · rwa [← Subtype.val_injective.encard_image, hN]

end Graph
