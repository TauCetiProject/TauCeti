/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Subgraphs of simple graphs

This file collects general lemmas for `SimpleGraph.Subgraph` extending Mathlib's subgraph API.

## Main results

* `SimpleGraph.Subgraph.encard_edgeSet_map`: mapping a subgraph along a graph homomorphism
  injective on its vertices preserves its edge-set extended cardinality `Set.encard` in `ℕ∞`, and
  `SimpleGraph.Subgraph.ncard_edgeSet_map`: mapping along an injective graph homomorphism
  preserves its `Set.ncard`.
* `SimpleGraph.subgraphInduceEquiv`: subgraphs of the induced graph `G.induce s` are the subgraphs
  of `G` whose vertices lie in `s`, and `SimpleGraph.ncard_edgeSet_subgraphInduceEquiv`: this
  preserves their numbers of edges.
-/

public section

namespace SimpleGraph.Subgraph

variable {V W : Type*}

/-- A graph homomorphism injective on the vertices of a subgraph preserves its edge-set extended
cardinality. -/
theorem encard_edgeSet_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (M : G.Subgraph) (hf : Set.InjOn f M.verts) :
    (M.map f).edgeSet.encard = M.edgeSet.encard := by
  rw [Subgraph.edgeSet_map]
  refine Set.InjOn.encard_image ?_
  intro e he e' he' heq
  revert he he' heq
  refine Sym2.inductionOn₂ e e' ?_
  intro a b c d hab hcd heq
  have h₁ := Subgraph.mem_edgeSet.mp hab
  have h₂ := Subgraph.mem_edgeSet.mp hcd
  have ha := M.edge_vert h₁
  have hb := M.edge_vert h₁.symm
  have hc := M.edge_vert h₂
  have hd := M.edge_vert h₂.symm
  simp only [Sym2.map_mk, Sym2.eq_iff] at heq ⊢
  exact heq.imp (fun h ↦ ⟨hf ha hc h.1, hf hb hd h.2⟩)
    (fun h ↦ ⟨hf ha hd h.1, hf hb hc h.2⟩)

/-- Mapping a subgraph along an injective graph homomorphism preserves the `Set.ncard` of its edge
set. -/
theorem ncard_edgeSet_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) (M : G.Subgraph) :
    (M.map f).edgeSet.ncard = M.edgeSet.ncard := by
  rw [Subgraph.edgeSet_map, Set.ncard_image_of_injective _ (Sym2.map.injective hf)]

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
