/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import TauCeti.Combinatorics.SimpleGraph.Basic
import TauCeti.Combinatorics.SimpleGraph.Maps
import TauCeti.Data.Sym.Sym2

/-!
# Subgraphs of simple graphs

This file collects general lemmas for `SimpleGraph.Subgraph` extending Mathlib's subgraph API.

## Main results

* `SimpleGraph.Subgraph.edgeSet_subset_sym2_support`: the edges of a subgraph are unordered pairs
  of vertices of its support.
* `SimpleGraph.Subgraph.encard_edgeSet_map`: mapping a subgraph along a graph homomorphism
  injective on its support preserves its edge-set extended cardinality `Set.encard` in `ℕ∞`, and
  `SimpleGraph.Subgraph.ncard_edgeSet_map`: it also preserves its `Set.ncard`.
* `SimpleGraph.subgraphInduceEquiv`: subgraphs of the induced graph `G.induce s` are the subgraphs
  of `G` whose vertices lie in `s`. It maps along the induced embedding, preserving edge counts.
* `SimpleGraph.Subgraph.map_comap_eq_inf`: the image of a subgraph's preimage along a graph
  homomorphism is its intersection with the image of the whole graph. For embeddings this is
  restriction to the range (`SimpleGraph.Subgraph.map_comap_eq_induce`).
* `SimpleGraph.Subgraph.comap_map_eq`: pulling back the image of a subgraph along an injective
  graph homomorphism recovers the original subgraph.
* `SimpleGraph.subgraphEquivOfLE`: for `G₁ ≤ G₂`, subgraphs of `G₁` are the subgraphs of `G₂` all
  of whose edges are edges of `G₁`.
* `SimpleGraph.Subgraph.symmDiffEdges M N`: the *edge symmetric difference* of two subgraphs,
  whose edges are those lying in exactly one of `M` and `N`, and
  `SimpleGraph.Subgraph.edgeSet_symmDiffEdges` and `SimpleGraph.Subgraph.spanningCoe_symmDiffEdges`:
  its edges and its spanning graph are the symmetric differences of those of `M` and `N`.
-/

public section

namespace SimpleGraph.Subgraph

variable {V W : Type*}

/-- Every edge of a subgraph has both endpoints in its support. This is the subgraph version of
`SimpleGraph.edgeSet_subset_sym2_iff` at `s = M.support`. -/
theorem edgeSet_subset_sym2_support {G : SimpleGraph V} (M : G.Subgraph) :
    M.edgeSet ⊆ M.support.sym2 := by
  rintro ⟨a, b⟩ h
  rw [Subgraph.mem_edgeSet] at h
  exact Set.mk_mem_sym2_iff.2 ⟨M.mem_support.2 ⟨b, h⟩, M.mem_support.2 ⟨a, h.symm⟩⟩

/-- Mapping a subgraph along a graph homomorphism that is injective on its support, the set of
endpoints of its edges, preserves its edge-set extended cardinality `Set.encard` in `ℕ∞`. The map
may identify isolated vertices of the subgraph with other vertices. -/
theorem encard_edgeSet_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (M : G.Subgraph) (hf : Set.InjOn f M.support) :
    (M.map f).edgeSet.encard = M.edgeSet.encard := by
  rw [Subgraph.edgeSet_map]
  exact (hf.sym2Map.mono M.edgeSet_subset_sym2_support).encard_image

/-- Mapping a subgraph along a graph homomorphism that is injective on its support preserves the
`Set.ncard` of its edge set. -/
theorem ncard_edgeSet_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (M : G.Subgraph) (hf : Set.InjOn f M.support) :
    (M.map f).edgeSet.ncard = M.edgeSet.ncard := by
  rw [Set.ncard_def, Set.ncard_def, encard_edgeSet_map f M hf]

/-- Pulling a subgraph back along a homomorphism and mapping forward again intersects it with the
image of the whole source graph. -/
theorem map_comap_eq_inf {G : SimpleGraph V} {H : SimpleGraph W}
    (M : H.Subgraph) (f : G →g H) : (M.comap f).map f = M ⊓ (⊤ : G.Subgraph).map f := by
  ext u v
  · rw [map_verts, comap_verts, Set.image_preimage_eq_inter_range, verts_inf, map_verts,
      verts_top, Set.image_univ]
  · simp only [map_adj, comap_adj, inf_adj, top_adj, Relation.Map]
    constructor
    · rintro ⟨x, y, ⟨hxy, hM⟩, rfl, rfl⟩
      exact ⟨hM, x, y, hxy, rfl, rfl⟩
    · rintro ⟨hM, x, y, hxy, rfl, rfl⟩
      exact ⟨x, y, ⟨hxy, hM⟩, rfl, rfl⟩

/-- Pulling a subgraph back along an embedding and mapping it forward again keeps precisely the
vertices and edges of the subgraph in the range of the embedding. -/
theorem map_comap_eq_induce {G : SimpleGraph V} {H : SimpleGraph W}
    (M : H.Subgraph) (f : G ↪g H) :
    (M.comap f.toHom).map f.toHom = M.induce (M.verts ∩ Set.range f) := by
  rw [M.map_comap_eq_inf]
  ext u v
  · rw [verts_inf, map_verts, Embedding.coe_toHom, verts_top, Set.image_univ, induce_verts]
  · simp only [inf_adj, map_adj, top_adj, Embedding.coe_toHom, induce_adj, Relation.Map]
    constructor
    · rintro ⟨hxy, x, y, -, rfl, rfl⟩
      exact ⟨⟨hxy.fst_mem, ⟨x, rfl⟩⟩, ⟨hxy.snd_mem, ⟨y, rfl⟩⟩, hxy⟩
    · rintro ⟨⟨-, x, rfl⟩, ⟨-, y, rfl⟩, hxy⟩
      exact ⟨hxy, x, y, f.map_adj_iff.mp hxy.adj_sub, rfl, rfl⟩

/-- Pulling back a subgraph mapped along an injective homomorphism recovers the subgraph. -/
@[simp]
theorem comap_map_eq {G : SimpleGraph V} {H : SimpleGraph W} (M : G.Subgraph)
    (f : G →g H) (hf : Function.Injective f) : (M.map f).comap f = M := by
  ext u v
  · rw [comap_verts, map_verts, hf.preimage_image]
  · simp only [comap_adj, map_adj, Relation.Map, hf.eq_iff]
    constructor
    · rintro ⟨-, x, y, hxy, rfl, rfl⟩
      exact hxy
    · intro huv
      exact ⟨huv.adj_sub, u, v, huv, rfl, rfl⟩

/-! ### The edge symmetric difference -/

section symmDiffEdges

open scoped symmDiff

variable {G : SimpleGraph V} {M N : G.Subgraph} {v w : V}

/-- The *edge symmetric difference* of two subgraphs `M` and `N` of `G`: its edges are the edges
lying in exactly one of `M` and `N`, and its vertices are the vertices of those edges. Unlike the
spanning subgraph `G.toSubgraph (M.spanningCoe ∆ N.spanningCoe) _`, which Mathlib's proof of
Tutte's theorem exchanges perfect matchings with, it has no isolated vertices, so exchanging an
alternating path in a matching that is not perfect again gives a matching. -/
def symmDiffEdges (M N : G.Subgraph) : G.Subgraph where
  verts := {v | ∃ w, Xor (M.Adj v w) (N.Adj v w)}
  Adj v w := Xor (M.Adj v w) (N.Adj v w)
  adj_sub h := (xor_def.mp h).elim (fun h ↦ h.1.adj_sub) (fun h ↦ h.1.adj_sub)
  edge_vert h := ⟨_, h⟩
  symm.symm _ _ h := by rwa [M.adj_comm, N.adj_comm]

@[simp]
theorem symmDiffEdges_adj : (M.symmDiffEdges N).Adj v w ↔ Xor (M.Adj v w) (N.Adj v w) :=
  Iff.rfl

@[simp]
theorem mem_verts_symmDiffEdges :
    v ∈ (M.symmDiffEdges N).verts ↔ ∃ w, Xor (M.Adj v w) (N.Adj v w) :=
  Iff.rfl

/-- The edge symmetric difference is commutative. -/
theorem symmDiffEdges_comm (M N : G.Subgraph) : M.symmDiffEdges N = N.symmDiffEdges M := by
  ext <;> simp [xor_comm]

/-- The edges of the edge symmetric difference are the symmetric difference of the edge sets. -/
@[simp]
theorem edgeSet_symmDiffEdges (M N : G.Subgraph) :
    (M.symmDiffEdges N).edgeSet = M.edgeSet ∆ N.edgeSet := by
  ext e
  induction e using Sym2.ind
  simp [Set.mem_symmDiff, xor_def]

/-- As a spanning graph, the edge symmetric difference is the symmetric difference of the spanning
graphs. -/
@[simp]
theorem spanningCoe_symmDiffEdges (M N : G.Subgraph) :
    (M.symmDiffEdges N).spanningCoe = M.spanningCoe ∆ N.spanningCoe := by
  ext
  simp

end symmDiffEdges

/-- Deleting the vertices of one of two vertex-disjoint subgraphs from their union recovers the
other subgraph. -/
theorem deleteVerts_sup_eq_left {G : SimpleGraph V} {M N : G.Subgraph}
    (hdisj : Disjoint M.verts N.verts) : (M ⊔ N).deleteVerts N.verts = M := by
  have havoid := Set.disjoint_left.1 hdisj
  ext x y
  · simp only [deleteVerts_verts, verts_sup, Set.mem_sdiff, Set.mem_union]
    exact ⟨fun h ↦ h.1.resolve_right h.2, fun hx ↦ ⟨Or.inl hx, havoid hx⟩⟩
  · simp only [deleteVerts_adj, verts_sup, sup_adj]
    constructor
    · rintro ⟨-, hx, -, _, h | h⟩
      · exact h
      · exact False.elim (hx h.fst_mem)
    · intro h
      exact ⟨Or.inl h.fst_mem, havoid h.fst_mem, Or.inl h.snd_mem,
        havoid h.snd_mem, Or.inl h⟩

end SimpleGraph.Subgraph

namespace SimpleGraph

variable {V W : Type*}

/-- Subgraphs of the induced graph `G.induce s` correspond to the subgraphs of `G` whose vertices
lie in `s`, by mapping along the inclusion `G.induce s ↪g G`. -/
@[expose, simps]
def subgraphInduceEquiv (G : SimpleGraph V) (s : Set V) :
    (G.induce s).Subgraph ≃ {M : G.Subgraph // M.verts ⊆ s} where
  toFun M := ⟨M.map (Embedding.induce s).toHom, by rintro _ ⟨v, -, rfl⟩; exact v.property⟩
  invFun M := M.val.comap (Embedding.induce s).toHom
  left_inv M := M.comap_map_eq _ (Embedding.induce (G := G) s).injective
  right_inv M := by
    apply Subtype.ext
    -- The forward value is a map and the inverse is a comap along the induced embedding.
    change (M.val.comap (Embedding.induce s).toHom).map (Embedding.induce s).toHom = M.val
    rw [M.val.map_comap_eq_induce, Embedding.range_induce, Set.inter_eq_left.mpr M.property,
      Subgraph.induce_self_verts]

/-- The subgraph of `G` corresponding to a subgraph `M` of `G.induce s` has as many edges as `M`. -/
@[simp↓]
theorem Subgraph.ncard_edgeSet_subgraphInduceEquiv {G : SimpleGraph V} {s : Set V}
    (M : (G.induce s).Subgraph) :
    (G.subgraphInduceEquiv s M).val.edgeSet.ncard = M.edgeSet.ncard := by
  rw [subgraphInduceEquiv_apply_coe]
  exact M.ncard_edgeSet_map _ (Embedding.induce (G := G) s).injective.injOn

/-- Subgraphs of a graph `G₁ ≤ G₂` correspond to the subgraphs of `G₂` all of whose edges are edges
of `G₁`, by mapping along the identity homomorphism `G₁ →g G₂`. -/
@[expose, simps]
def subgraphEquivOfLE {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    G₁.Subgraph ≃ {M : G₂.Subgraph // M.edgeSet ⊆ G₁.edgeSet} where
  toFun M := ⟨M.map (Hom.ofLE h), by simpa using M.edgeSet_subset⟩
  invFun M := M.val.comap (Hom.ofLE h)
  left_inv M := M.comap_map_eq _ Function.injective_id
  right_inv M := by
    apply Subtype.ext
    -- The forward value is a map and the inverse is a comap along the spanning inclusion.
    change (M.val.comap (Hom.ofLE h)).map (Hom.ofLE h) = M.val
    rw [M.val.map_comap_eq_inf, inf_eq_left]
    constructor
    · simp
    · intro u v huv
      exact ⟨u, v, Subgraph.top_adj.mpr (M.property (Subgraph.mem_edgeSet.mpr huv)), rfl, rfl⟩

end SimpleGraph
