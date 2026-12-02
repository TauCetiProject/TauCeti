/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph

import TauCeti.Combinatorics.SimpleGraph.Basic

/-!
# Subgraphs of simple graphs

This file collects general lemmas for `SimpleGraph.Subgraph` extending Mathlib's subgraph API.

## Main results

* `SimpleGraph.Subgraph.encard_edgeSet_map`: mapping a subgraph along an injective graph
  homomorphism preserves its edge-set extended cardinality `Set.encard` in `ℕ∞`, and
  `SimpleGraph.Subgraph.ncard_edgeSet_map` its `Set.ncard`.
* `SimpleGraph.subgraphInduceEquiv`: subgraphs of the induced graph `G.induce s` are the subgraphs
  of `G` whose vertices lie in `s`, and `SimpleGraph.ncard_edgeSet_subgraphInduceEquiv`: this
  preserves their numbers of edges.
* `SimpleGraph.Subgraph.symmDiffEdges M N`: the *edge symmetric difference* of two subgraphs,
  whose edges are those lying in exactly one of `M` and `N`, and
  `SimpleGraph.Subgraph.edgeSet_symmDiffEdges` and `SimpleGraph.Subgraph.spanningCoe_symmDiffEdges`:
  its edges and its spanning graph are the symmetric differences of those of `M` and `N`.
-/

public section

namespace SimpleGraph.Subgraph

variable {V W : Type*}

/-- Mapping a subgraph along an injective graph homomorphism preserves its edge-set extended
cardinality `Set.encard` in `ℕ∞`. -/
theorem encard_edgeSet_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) (M : G.Subgraph) :
    (M.map f).edgeSet.encard = M.edgeSet.encard := by
  rw [Subgraph.edgeSet_map, (Sym2.map.injective hf).encard_image]

/-- Mapping a subgraph along an injective graph homomorphism preserves the `Set.ncard` of its edge
set. -/
theorem ncard_edgeSet_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) (M : G.Subgraph) :
    (M.map f).edgeSet.ncard = M.edgeSet.ncard := by
  rw [Subgraph.edgeSet_map, Set.ncard_image_of_injective _ (Sym2.map.injective hf)]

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
  exact Subgraph.ncard_edgeSet_map _ (Embedding.induce (G := G) s).injective M

end SimpleGraph
