/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph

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
  of `G` whose vertices lie in `s`, and `SimpleGraph.ncard_edgeSet_subgraphInduceEquiv`: this
  preserves their numbers of edges.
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
  left_inv M := by
    ext v
    · simp
    · simpa [Relation.Map] using fun h ↦ M.adj_sub h
  right_inv M := by
    ext v w
    · simpa using fun h ↦ M.property h
    · simp only [Subgraph.map_adj, Subgraph.comap_adj, Relation.Map]
      refine ⟨?_, fun h ↦ ⟨⟨v, M.property (M.val.edge_vert h)⟩,
        ⟨w, M.property (M.val.edge_vert h.symm)⟩, ⟨M.val.adj_sub h, h⟩, rfl, rfl⟩⟩
      rintro ⟨_, _, ⟨-, h⟩, rfl, rfl⟩
      exact h

/-- The subgraph of `G` corresponding to a subgraph `M` of `G.induce s` has as many edges as `M`. -/
theorem ncard_edgeSet_subgraphInduceEquiv {G : SimpleGraph V} {s : Set V}
    (M : (G.induce s).Subgraph) :
    (G.subgraphInduceEquiv s M).val.edgeSet.ncard = M.edgeSet.ncard := by
  rw [subgraphInduceEquiv_apply_coe]
  exact Subgraph.ncard_edgeSet_map _ M (Embedding.induce (G := G) s).injective.injOn

end SimpleGraph
