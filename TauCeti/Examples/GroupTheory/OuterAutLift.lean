/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import TauCeti.GroupTheory.Automorphism.NonDescent.Examples
public import TauCeti.GroupTheory.Automorphism.OuterLift

/-!
# Check: the outer action on `Rep(F₂, S₃)` lifts to `Hom(F₂, S₃)` as an action on sets

For the free group `F₂` on two generators and `S₃ = Equiv.Perm (Fin 3)`, the based action of
`MulAut F₂` on `Hom(F₂, S₃)` does not descend to `TauCeti.OuterAut F₂`
(`TauCeti.not_exists_outerAut_hom_perm_freeGroupSymThree`). Nevertheless the action of
`TauCeti.OuterAut F₂` on the `11` classes of `Rep(F₂, S₃)` lifts to an action on the `36` points
of `Hom(F₂, S₃)` making the quotient map equivariant
(`MonoidHom.ConjugacyClass.exists_hom_perm_lift_of_hom_outerAut`): a lift of the action on sets
always exists, and what fails is only that the based action is such a lift.

The count of classes is Burnside's lemma for `S₃` acting by simultaneous conjugation on pairs:
`(36 + 3 · 4 + 2 · 9) / 6 = 11`, the identity fixing all `36` pairs, each of the three
transpositions the `2² = 4` pairs in its centralizer, and each of the two `3`-cycles the `3² = 9`
pairs in its centralizer.

## Main results

* `TauCeti.Examples.OuterAutLift.natCard_hom`: `Hom(F₂, S₃)` has `36` elements.
* `TauCeti.Examples.OuterAutLift.natCard_conjugacyClass`: `Rep(F₂, S₃)` has `11` elements.
* `TauCeti.Examples.OuterAutLift.exists_outerAut_hom_perm_lift`: the action of
  `TauCeti.OuterAut F₂` on `Rep(F₂, S₃)` lifts to `Hom(F₂, S₃)`.
-/

public section

open _root_.MulAction

namespace TauCeti.Examples.OuterAutLift

/-- `Hom(F₂, S₃)` has `6² = 36` elements: a homomorphism from `F₂` is a pair of elements. -/
theorem natCard_hom : Nat.card (FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)) = 36 := by
  rw [← Nat.card_congr FreeGroup.lift, Nat.card_fun, Nat.card_perm, Nat.card_eq_fintype_card,
    Fintype.card_fin, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- Conjugating the values of a pair conjugates the homomorphism it defines. -/
theorem lift_smul (k : ConjAct (Equiv.Perm (Fin 3))) (v : Fin 2 → Equiv.Perm (Fin 3)) :
    FreeGroup.lift (k • v) = k • FreeGroup.lift v := by
  ext i
  simp [MonoidHom.conjAct_smul_def, ConjAct.smul_def, MulAut.conj_apply]

/-- `Rep(F₂, S₃)` is the set of pairs in `S₃` up to simultaneous conjugation. -/
def conjugacyClassEquiv :
    Quotient (orbitRel (ConjAct (Equiv.Perm (Fin 3))) (Fin 2 → Equiv.Perm (Fin 3))) ≃
      MonoidHom.ConjugacyClass (FreeGroup (Fin 2)) (Equiv.Perm (Fin 3)) :=
  Quotient.congr FreeGroup.lift fun v w ↦ by
    change v ∈ orbit _ w ↔ FreeGroup.lift v ∈ orbit _ (FreeGroup.lift w)
    simp only [mem_orbit_iff, ← lift_smul, EmbeddingLike.apply_eq_iff_eq]

/-- **`Rep(F₂, S₃)` has `11` elements**, by Burnside's lemma: the `6` elements of `S₃` fix
`36 + 3 · 4 + 2 · 9 = 66` pairs in total. -/
theorem natCard_conjugacyClass :
    Nat.card (MonoidHom.ConjugacyClass (FreeGroup (Fin 2)) (Equiv.Perm (Fin 3))) = 11 := by
  classical
  rw [← Nat.card_congr conjugacyClassEquiv, Nat.card_eq_fintype_card]
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group (ConjAct (Equiv.Perm (Fin 3)))
    (Fin 2 → Equiv.Perm (Fin 3))
  have hsum : ∑ g : ConjAct (Equiv.Perm (Fin 3)),
      Fintype.card (fixedBy (Fin 2 → Equiv.Perm (Fin 3)) g) = 66 := by
    decide
  have hcard : Fintype.card (ConjAct (Equiv.Perm (Fin 3))) = 6 := by
    decide
  rw [hsum, hcard] at h
  omega

/-- **The outer action on `Rep(F₂, S₃)` lifts to `Hom(F₂, S₃)`** as an action on sets, although
the based action does not descend (`TauCeti.not_exists_outerAut_hom_perm_freeGroupSymThree`). -/
theorem exists_outerAut_hom_perm_lift :
    ∃ a : OuterAut (FreeGroup (Fin 2)) →* Equiv.Perm (FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)),
      ∀ φ ρ, (a φ ρ).conjugacyClass = φ • ρ.conjugacyClass :=
  MonoidHom.ConjugacyClass.exists_hom_perm_lift_of_hom_outerAut (MonoidHom.id _)

end TauCeti.Examples.OuterAutLift
