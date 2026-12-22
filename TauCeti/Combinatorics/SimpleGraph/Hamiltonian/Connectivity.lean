/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hamiltonian.Toughness
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Vertex.Connectivity
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Vertex connectivity from Hamiltonicity

A Hamiltonian graph on a nontrivial vertex type is two-vertex-connected: deleting fewer than
two vertices leaves a preconnected graph. This necessary condition rules out Hamiltonian cycles
in graphs with a cut vertex.

Nontriviality is essential because a graph on one vertex is Hamiltonian by convention,
but is not two-vertex-connected.

A graph on at least four vertices whose every vertex deletion is Hamiltonian is
three-vertex-connected.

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

/-- A graph on at least four vertices whose every vertex deletion is Hamiltonian remains
connected after deleting fewer than three vertices. -/
theorem isVertexConnected_three_of_isHamiltonian_induce_ne (hcard : 3 < Fintype.card V)
    (hG : ∀ v, (G.induce {w | w ≠ v}).IsHamiltonian) : G.IsVertexConnected 3 := by
  classical
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hcard
  · lift s to Finset V using Set.encard_lt_top_iff.1 (hs.trans (ENat.natCast_lt_top 3))
    rw [Set.encard_coe_eq_coe_finsetCard] at hs
    have hscard : s.card < 3 := by exact_mod_cast hs
    by_cases hempty : s = ∅
    · subst s
      intro u v
      obtain ⟨w, -, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {u.val, v.val}) (t := Finset.univ)
        (by simpa using Finset.card_le_two.trans_lt (by omega : 2 < Fintype.card V))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
      obtain ⟨p⟩ := (hG w).connected.preconnected ⟨u.val, Ne.symm hw.1⟩ ⟨v.val, Ne.symm hw.2⟩
      exact ⟨(p.map (Embedding.induce _).toHom).induce _ (fun _ _ ↦ by simp)⟩
    · obtain ⟨v, hv⟩ := Finset.ne_empty_iff_nonempty.mp hempty
      apply subsingleton_connectedComponent_iff.1
      apply Finite.card_le_one_iff_subsingleton.1
      by_cases htwo : 1 < s.card
      · have := card_connectedComponent_induce_compl_lt_of_isHamiltonian_induce_ne
          (hG v) hv htwo
        omega
      · exact (card_connectedComponent_induce_compl_le_of_isHamiltonian_induce_ne
          (hG v) hv).trans (by omega)

end SimpleGraph
