/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.SimpleGraph
public import TauCeti.Combinatorics.MultiDigraph.VertexExpansion

/-!
# Examples of vertex expansion

The complete graph on `n` vertices expands singletons by `n - 1`. A single arc on two vertices
gives a bipartite vertex expander when its source forms the left part.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complete graph on `n` vertices is a `(1, n - 1)` vertex expander: a single vertex has the
other `n - 1` vertices as out-neighbours. -/
theorem isVertexExpander_top_toMultiDigraph :
    (⊤ : SimpleGraph V).toMultiDigraph.IsVertexExpander 1 (Fintype.card V - 1) := by
  refine TauCeti.MultiDigraph.isVertexExpander_one_iff.2 fun v ↦ ?_
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨v⟩
  rw [outNeighborFinset_toMultiDigraph, Finset.singleton_biUnion, neighborFinset_top,
    Finset.card_compl, Finset.card_singleton, Nat.cast_sub hV]
  simp

end SimpleGraph

namespace TauCeti.MultiDigraph

/- A single edge from `0` to `1` on two vertices is a `(1, 1)` bipartite vertex expander with left
part `{0}`, in the class `Bip(1, 1)`. -/
example :
    (⟨fun _ ↦ 0, fun _ ↦ 1⟩ : MultiDigraph (Fin 2) Unit).IsBipartiteVertexExpander {0} 1 1 1 1 := by
  refine ⟨⟨rfl, by rw [card_compl, card_singleton, Fintype.card_fin], by simp,
    fun {u} hu ↦ ?_⟩, fun {S} hS _ ↦ ?_⟩
  · rw [← card_outEdges, card_eq_one]
    exact ⟨(), by ext; simp [mem_singleton.1 hu]⟩
  · rcases subset_singleton_iff.1 hS with rfl | rfl
    · simp
    · have h1 : (⟨fun _ ↦ 0, fun _ ↦ 1⟩ : MultiDigraph (Fin 2) Unit).outNeighborFinset {0} =
          {1} := by
        ext w
        simp [eq_comm]
      simp [h1]

end TauCeti.MultiDigraph
