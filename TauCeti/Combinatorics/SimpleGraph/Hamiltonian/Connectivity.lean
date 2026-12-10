/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Toughness
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Two-connectivity of Hamiltonian graphs

A Hamiltonian graph on a nontrivial vertex type is two-vertex-connected: deleting fewer than
two vertices leaves a preconnected graph. This necessary condition rules out Hamiltonian cycles
in graphs with a cut vertex.

Nontriviality is essential because a graph on one vertex is Hamiltonian by convention,
but is not two-vertex-connected.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Exercise 4.2.1 (a).
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- A Hamiltonian graph on a nontrivial vertex type is two-vertex-connected
(Bondy–Murty, Exercise 4.2.1 (a)). -/
theorem IsHamiltonian.isVertexConnected_two [Nontrivial V] (hG : G.IsHamiltonian) :
    G.IsVertexConnected 2 := by
  classical
  have hcard : 3 ≤ Fintype.card V := by
    have := Fintype.one_lt_card (α := V)
    by_contra! hlt
    exact not_isHamiltonian_of_card_eq_two (by omega) hG
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard
  · lift s to Finset V using Set.encard_lt_top_iff.1 (hs.trans (ENat.natCast_lt_top 2))
    rw [Set.encard_coe_eq_coe_finsetCard] at hs
    have hscard : s.card < 2 := by exact_mod_cast hs
    by_cases hempty : s = ∅
    · subst s
      intro u v
      obtain ⟨p⟩ := hG.connected.preconnected u.val v.val
      exact ⟨p.induce _ (fun _ _ ↦ by simp)⟩
    · apply subsingleton_connectedComponent_iff.1
      apply Finite.card_le_one_iff_subsingleton.1
      exact (hG.card_connectedComponent_induce_compl_le
        (Finset.ne_empty_iff_nonempty.1 hempty)).trans (by omega)

end SimpleGraph
