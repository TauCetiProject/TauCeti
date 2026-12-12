/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Petersen.Basic
public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Connectivity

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
  exact isVertexConnected_three_of_isHamiltonian_induce_ne
    (by simp [petersenGraph_card.1]) isHamiltonian_petersenGraph_induce_ne

/-- The vertex connectivity of the Petersen graph is exactly three. -/
@[simp]
theorem vertexConnectivity_petersenGraph : petersenGraph.vertexConnectivity = 3 := by
  classical
  have : Nontrivial {s : Finset (Fin 5) | s.card = 2} :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [petersenGraph_card.1]; decide)
  apply le_antisymm
  · exact petersenGraph.vertexConnectivity_le_edgeConnectivity.trans
      ((petersenGraph.edgeConnectivity_le_degree ⟨{0, 1}, by decide⟩).trans_eq
        (by rw [petersenGraph_card.2.1, Nat.cast_ofNat]))
  · exact (isVertexConnected_iff_le_vertexConnectivity 3).1 isVertexConnected_petersenGraph

end TauCeti
