/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import TauCeti.Combinatorics.SimpleGraph.Walk.Labels

/-!
# Component bounds after vertex deletion

Using Mathlib's `SimpleGraph.Walk.IsHamiltonian` and `SimpleGraph.IsHamiltonian`,
we bound the component count of the induced complement of a vertex set in
`SimpleGraph.Walk.IsHamiltonian.card_connectedComponent_induce_compl_le_add_one` and
`SimpleGraph.IsHamiltonian.card_connectedComponent_induce_compl_le`.

If deleting a vertex `v` leaves a Hamiltonian graph, deleting any set containing `v` leaves at most
as many components as deleted vertices, and strictly fewer when the set has at least two vertices,
in `SimpleGraph.card_connectedComponent_induce_compl_le_of_isHamiltonian_induce_ne` and
`SimpleGraph.card_connectedComponent_induce_compl_lt_of_isHamiltonian_induce_ne`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Theorem 4.2 and Exercise 4.2.3.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a b : V}

variable [DecidableEq V]

/-- After vertex deletion a Hamiltonian path gives at most one component per deleted vertex,
with one additional component allowed if the initial vertex survives. -/
theorem Walk.IsHamiltonian.card_connectedComponent_induce_compl_le {p : G.Walk a b}
    (hp : p.IsHamiltonian) (S : Finset V) :
    Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent ≤
      S.card + (if a ∈ S then 0 else 1) := by
  classical
  let H := G.induce ((S : Set V)ᶜ)
  let f (v : V) := if hv : v ∈ S then none else some (H.connectedComponentMk ⟨v, hv⟩)
  have hf : ∀ ⦃u v c d⦄, G.Adj u v → f u = some c → f v = some d → c = d := by
    intro u v c d huv hc hd
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
      simp only [f, hu, hv, dite_true, dite_false, reduceCtorEq, Option.some.injEq] at hc hd
    exact hc.symm.trans ((ConnectedComponent.connectedComponentMk_eq_of_adj
      (G := H) (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv).trans hd)
  let T := (p.support.filterMap f).toFinset
  have hall (c : H.ConnectedComponent) : c ∈ T :=
    ConnectedComponent.ind (fun v ↦ List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨v.val, hp.mem_support _, dite_eq_right v.property⟩)) c
  let : Fintype H.ConnectedComponent := ⟨T, hall⟩
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.eq_univ_of_forall hall]
  have hcount : p.support.countP (fun v ↦ (f v).isNone) = S.card := by
    have hfilter : p.support.toFinset.filter (fun v ↦ (f v).isNone) = S := by
      ext v
      by_cases hv : v ∈ S <;> simp [f, hv, hp.mem_support]
    simpa only [hfilter, Bool.decide_eq_true] using
      (hp.isPath.support_nodup.card_eq_countP (P := fun v ↦ (f v).isNone)).symm
  have ha : (if (f a).isNone then 0 else 1) = (if a ∈ S then 0 else 1) := by
    by_cases h : a ∈ S <;> simp [f, h]
  simpa only [hcount, ha] using p.card_toFinset_filterMap_support_le f hf

/-- Deleting `S` from a graph with a Hamiltonian path leaves at most `S.card + 1` components
(Bondy–Murty, Exercise 4.2.3). -/
theorem Walk.IsHamiltonian.card_connectedComponent_induce_compl_le_add_one {p : G.Walk a b}
    (hp : p.IsHamiltonian) (S : Finset V) :
    Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent ≤ S.card + 1 := by
  have h := hp.card_connectedComponent_induce_compl_le S
  exact h.trans (Nat.add_le_add_left (by split <;> omega) _)

/-- Deleting a nonempty vertex set `S` from a Hamiltonian graph leaves at most `S.card`
components (Bondy–Murty, Theorem 4.2). -/
theorem IsHamiltonian.card_connectedComponent_induce_compl_le [Fintype V]
    (hG : G.IsHamiltonian) {S : Finset V} (hS : S.Nonempty) :
    Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent ≤ S.card := by
  obtain ⟨v, hv⟩ := hS
  by_cases hV : Subsingleton V
  · have : IsEmpty (↑((S : Set V)ᶜ)) :=
      ⟨fun w ↦ w.property (hV.elim v w.val ▸ hv)⟩
    simp
  · let : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
    obtain ⟨p, hp⟩ := hG.exists_isHamiltonianCycle v
    simpa only [ite_eq_left hv, Nat.add_zero] using
      hp.isHamiltonian_dropLast.card_connectedComponent_induce_compl_le S

/-- If deleting `v` leaves a Hamiltonian graph, deleting a set of at least two vertices
containing `v` leaves strictly fewer components than deleted vertices. -/
theorem card_connectedComponent_induce_compl_lt_of_isHamiltonian_induce_ne [Fintype V] {v : V}
    (hG : (G.induce {w | w ≠ v}).IsHamiltonian) {S : Finset V}
    (hv : v ∈ S) (hS : 1 < S.card) :
    Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent < S.card := by
  classical
  let T := S.subtype (· ≠ v)
  have hTcard : T.card + 1 = S.card := by
    simp only [T, Finset.card_subtype, Finset.filter_ne']
    exact Finset.card_erase_add_one hv
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  let e : ((G.induce {w | w ≠ v}).induce ((T : Set {w : V // w ≠ v})ᶜ)) ≃g
      G.induce ((S : Set V)ᶜ) :=
    { toEquiv :=
        (Equiv.subtypeEquivRight fun w ↦ by
          simp only [T, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_subtype]).trans
          (Equiv.subtypeSubtypeEquivSubtype fun hw he ↦ hw (he ▸ hv))
      map_rel_iff' := by intros; rfl }
  rw [← Nat.card_congr e.connectedComponentEquiv]
  have := hG.card_connectedComponent_induce_compl_le hT
  omega

/-- If deleting `v` leaves a Hamiltonian graph, deleting any set containing `v` leaves
at most as many components as deleted vertices. -/
theorem card_connectedComponent_induce_compl_le_of_isHamiltonian_induce_ne [Fintype V] {v : V}
    (hG : (G.induce {w | w ≠ v}).IsHamiltonian) {S : Finset V} (hv : v ∈ S) :
    Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent ≤ S.card := by
  by_cases hcard : 1 < S.card
  · exact (card_connectedComponent_induce_compl_lt_of_isHamiltonian_induce_ne
      hG hv hcard).le
  · have hS : S = {v} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨hv, fun w hw ↦ (Finset.card_le_one.mp (le_of_not_gt hcard)) w hw v hv⟩
    subst S
    have heq : (({v} : Finset V) : Set V)ᶜ = {w | w ≠ v} := by ext; simp
    rw [heq, card_connectedComponent_eq_one_iff.mpr hG.connected]
    simp

end SimpleGraph
