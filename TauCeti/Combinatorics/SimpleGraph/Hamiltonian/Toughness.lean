/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Component bounds after vertex deletion

Using Mathlib's `SimpleGraph.Walk.IsHamiltonian` and `SimpleGraph.IsHamiltonian`,
we bound the component count of the induced complement of a vertex set in
`SimpleGraph.Walk.IsHamiltonian.card_connectedComponent_induce_compl_le_add_one` and
`SimpleGraph.IsHamiltonian.card_connectedComponent_induce_compl_le`.

## References

* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, North-Holland, 1976,
  Theorem 4.2 and Exercise 4.2.3.
-/

public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {a b : V}

/-- Along a walk labelled by `f`, if adjacent labelled vertices have equal labels, the distinct
labels number at most the unlabelled visits plus one if the first vertex is labelled. -/
theorem Walk.card_toFinset_filterMap_support_le {C : Type*} [DecidableEq C]
    (p : G.Walk a b) (f : V → Option C)
    (hf : ∀ ⦃u v c d⦄, G.Adj u v → f u = some c → f v = some d → c = d) :
    (p.support.filterMap f).toFinset.card ≤
      p.support.countP (fun v ↦ (f v).isNone) + (if (f a).isNone then 0 else 1) := by
  induction p with
  | @nil u =>
    cases h : f u <;> simp [support_nil, h]
  | @cons u v w huv p ih =>
    rw [support_cons, List.countP_cons]
    cases hu : f u with
    | none =>
      rw [List.filterMap_cons_none hu]
      simp only [Option.isNone_none, ite_true, Nat.add_zero]
      exact ih.trans (Nat.add_le_add_left (by split <;> omega) _)
    | some c =>
      rw [List.filterMap_cons_some hu, List.toFinset_cons]
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false, Nat.add_zero]
      cases hv : f v with
      | none =>
        refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
        simpa only [hv, Option.isNone_none, ite_true, Nat.add_zero] using ih
      | some d =>
        have hc : c ∈ (p.support.filterMap f).toFinset := List.mem_toFinset.mpr
          (List.mem_filterMap.mpr ⟨v, p.start_mem_support, hf huv hu hv ▸ hv⟩)
        simpa only [Finset.insert_eq_of_mem hc, hv, Option.isNone_some, Bool.false_eq_true,
          ite_false] using ih

variable [DecidableEq V]
/-- After vertex deletion a Hamiltonian path gives at most one component per deleted vertex,
with one additional component allowed if the initial vertex survives. -/
theorem Walk.IsHamiltonian.card_connectedComponent_induce_compl_le {p : G.Walk a b}
    (hp : p.IsHamiltonian) (S : Finset V) :
    Nat.card (G.induce ((S : Set V)ᶜ)).ConnectedComponent ≤
      S.card + (if a ∈ S then 0 else 1) := by
  classical
  let H := G.induce ((S : Set V)ᶜ)
  let f (v : V) : Option H.ConnectedComponent :=
    if hv : v ∈ S then none else some (H.connectedComponentMk ⟨v, hv⟩)
  have hf : ∀ ⦃u v c d⦄, G.Adj u v → f u = some c → f v = some d → c = d := by
    intro u v c d huv hc hd
    simp only [f] at hc hd
    split at hc <;> split at hd <;> simp only [reduceCtorEq, Option.some.injEq] at hc hd
    rename_i hu hv
    exact hc.symm.trans ((ConnectedComponent.connectedComponentMk_eq_of_adj
      (G := H) (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) huv).trans hd)
  let T := (p.support.filterMap f).toFinset
  have hall (c : H.ConnectedComponent) : c ∈ T := by
    refine ConnectedComponent.ind (fun v ↦ ?_) c
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr
      ⟨v.val, hp.mem_support _, dite_eq_right v.property⟩)
  let : Fintype H.ConnectedComponent := ⟨T, hall⟩
  have hcard : Nat.card H.ConnectedComponent = T.card := Nat.card_eq_fintype_card
  have hcount : p.support.countP (fun v ↦ (f v).isNone) = S.card := by
    have hfilter : p.support.toFinset.filter (fun v ↦ (f v).isNone) = S := by
      ext v
      by_cases hv : v ∈ S <;> simp [f, hv, hp.mem_support]
    simpa only [hfilter, Bool.decide_eq_true] using
      (hp.isPath.support_nodup.card_eq_countP (P := fun v ↦ (f v).isNone)).symm
  have ha : (if (f a).isNone then 0 else 1) = (if a ∈ S then 0 else 1) := by
    by_cases h : a ∈ S <;> simp [f, h]
  exact hcard.trans_le (by simpa only [hcount, ha] using p.card_toFinset_filterMap_support_le f hf)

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

end SimpleGraph
