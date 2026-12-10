/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Petersen.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Toughness

/-!
# Vertex connectivity of the Petersen graph

The Petersen graph is three-vertex-connected, and its vertex connectivity is exactly three.
Thus deleting any two vertices leaves it connected, while some deletion of three vertices
disconnects it.

The lower bound uses the Hamiltonicity of every vertex deletion and the resulting strict
component bound after deleting at least two vertices. The upper bound follows from the degree
three of each vertex and Whitney's inequality.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Chapter 4, the Petersen graph example following Theorem 4.2.
-/

public section

namespace TauCeti

open SimpleGraph

/-- The Petersen graph remains connected after deleting fewer than three vertices. -/
theorem isVertexConnected_petersenGraph : petersenGraph.IsVertexConnected 3 := by
  classical
  rw [isVertexConnected_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card, petersenGraph_card.1]; decide,
    fun {s} hs ↦ ?_⟩
  lift s to Finset {s : Finset (Fin 5) | s.card = 2} using
    Set.encard_lt_top_iff.1 (hs.trans (ENat.natCast_lt_top 3))
  rw [Set.encard_coe_eq_coe_finsetCard] at hs
  have hcard : s.card < 3 := by exact_mod_cast hs
  by_cases hempty : s = ∅
  · subst s
    obtain ⟨w, p, hp⟩ := exists_isHamiltonian_walk_petersenGraph ⟨{0, 1}, by decide⟩
    intro u v
    obtain ⟨q⟩ := hp.connected.preconnected u.val v.val
    exact ⟨q.induce _ (fun _ _ ↦ by simp)⟩
  · obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hempty
    apply subsingleton_connectedComponent_iff.1
    apply Finite.card_le_one_iff_subsingleton.1
    by_cases htwo : 1 < s.card
    · have := card_connectedComponent_induce_compl_lt_of_isHamiltonian_induce_ne
        (isHamiltonian_petersenGraph_induce_ne v) hv htwo
      omega
    · exact (card_connectedComponent_petersenGraph_induce_compl_le ⟨v, hv⟩).trans
        (by omega)

/-- The vertex connectivity of the Petersen graph is exactly three. -/
@[simp]
theorem vertexConnectivity_petersenGraph : petersenGraph.vertexConnectivity = 3 := by
  classical
  have : Nontrivial {s : Finset (Fin 5) | s.card = 2} :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [petersenGraph_card.1]; decide)
  apply le_antisymm
  · exact petersenGraph.vertexConnectivity_le_edgeConnectivity.trans
      ((petersenGraph.edgeConnectivity_le_degree ⟨{0, 1}, by decide⟩).trans_eq
        (by rw [petersenGraph_card.2.1]; rfl))
  · exact (isVertexConnected_iff_le_vertexConnectivity 3).1 isVertexConnected_petersenGraph

end TauCeti
