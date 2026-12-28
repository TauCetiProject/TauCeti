/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Counting the orbits that meet a predicate

For an action of a group `G` on a type `T` and a predicate `P` on `T`,
`TauCeti.orbitsMeeting G P` is the number of orbits of `G` that contain an element satisfying `P`.
When `P` is invariant under `G`, these are the orbits contained in `{t | P t}`, so
`orbitsMeeting G P` counts the elements satisfying `P` up to the action. This is how the entries of
the twelvefold way count maps, injections and surjections up to relabelling.

The count is usually computed by identifying the orbits with a concrete type `β`: if
`e : orbitRel.Quotient G T ≃ β` reads `P` as a predicate `Q` on `β`, then `orbitsMeeting G P` is
the number of elements of `β` satisfying `Q` (`TauCeti.orbitsMeeting_eq_natCard_of_equiv`). Such an
identification comes from any surjection `φ : T → β` that takes equal values exactly on the points
of one orbit (`TauCeti.exists_equiv_orbitRel_quotient`).

## Main declarations

* `TauCeti.orbitsMeeting`: the number of orbits meeting a predicate.
* `TauCeti.exists_equiv_orbitRel_quotient`: a surjection whose fibres are the orbits identifies the
  orbits with its target.
* `TauCeti.orbitsMeeting_eq_natCard_of_equiv`: its computation through an identification of the
  orbits.
* `TauCeti.orbitsMeeting_true`: with no condition, it is the number of orbits.
-/

public section

open MulAction

namespace TauCeti

variable (G : Type*) {T : Type*} [Group G] [MulAction G T]

/-- The number of orbits of the action of `G` on `T` that contain an element satisfying `P`.
It is `0` if infinitely many orbits do, following the convention of `Set.ncard`. -/
noncomputable def orbitsMeeting (P : T → Prop) : ℕ :=
  (Quotient.mk (orbitRel G T) '' {t | P t}).ncard

/-- The number of orbits meeting `P` is the cardinality of the type of orbits containing an element
satisfying `P`. -/
theorem orbitsMeeting_eq_natCard (P : T → Prop) :
    orbitsMeeting G P =
      Nat.card {ω : orbitRel.Quotient G T // ∃ t, P t ∧ Quotient.mk (orbitRel G T) t = ω} := by
  rw [orbitsMeeting, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => by
    simp only [Set.mem_image, Set.mem_ofPred_eq])

variable {G}

/-- If a surjective map `φ` identifies the same elements as the orbits of an action, the orbits
are identified with the target of `φ`. -/
theorem exists_equiv_orbitRel_quotient {β : Type*} {φ : T → β}
    (hφ : ∀ s t, orbitRel G T s t ↔ φ s = φ t) (hsurj : Function.Surjective φ) :
    ∃ e : orbitRel.Quotient G T ≃ β, ∀ t, e (Quotient.mk _ t) = φ t :=
  ⟨(Quotient.congrRight fun s t => (hφ s t).trans Setoid.ker_def.symm).trans
    (Setoid.quotientKerEquivOfSurjective φ hsurj), fun _ => rfl⟩

/-- **Counting orbits through an identification**: if an identification `e` of the orbits with a
type `β` reads the predicate `P` as `Q`, the number of orbits meeting `P` is the number of elements
of `β` satisfying `Q`. -/
theorem orbitsMeeting_eq_natCard_of_equiv {β : Type*} (e : orbitRel.Quotient G T ≃ β)
    {P : T → Prop} {Q : β → Prop} (hPQ : ∀ t, P t ↔ Q (e (Quotient.mk (orbitRel G T) t))) :
    orbitsMeeting G P = Nat.card {b // Q b} := by
  rw [orbitsMeeting_eq_natCard]
  refine Nat.card_congr (e.subtypeEquiv fun ω => ?_)
  induction ω using Quotient.inductionOn with
  | h t =>
    refine ⟨fun ⟨s, hs, hst⟩ => ?_, fun h => ⟨t, (hPQ t).2 h, rfl⟩⟩
    rw [← hst]
    exact (hPQ s).1 hs

variable (G T)

/-- With no condition, `orbitsMeeting` counts all orbits. -/
@[simp]
theorem orbitsMeeting_true :
    orbitsMeeting G (fun _ : T => True) = Nat.card (orbitRel.Quotient G T) := by
  rw [orbitsMeeting_eq_natCard_of_equiv (Equiv.refl _) (Q := fun _ => True) fun _ => Iff.rfl]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)

end TauCeti
