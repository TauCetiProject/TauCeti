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
  injective on its vertices preserves its edge-set extended cardinality in `ℕ∞`.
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

end SimpleGraph.Subgraph
