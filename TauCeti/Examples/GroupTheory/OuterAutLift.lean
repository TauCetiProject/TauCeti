/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.NonDescent.Examples
public import TauCeti.GroupTheory.Automorphism.OuterLift
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Tuple.Examples

/-!
# Check: the outer action on `Rep(F₂, S₃)` lifts to `Hom(F₂, S₃)` as an action on sets

For the free group `F₂` on two generators and `S₃ = Equiv.Perm (Fin 3)`, the based action of
`MulAut F₂` on `Hom(F₂, S₃)` does not descend to `TauCeti.OuterAut F₂`
(`TauCeti.not_exists_outerAut_hom_perm_freeGroupSymThree`). Nevertheless the action of
`TauCeti.OuterAut F₂` on the `11` classes of `Rep(F₂, S₃)`
(`TauCeti.FreeGroup.card_conjugacyClass_freeGroup_fin_two_perm_fin_three`) lifts to an action on
the `36` points of `Hom(F₂, S₃)`
(`TauCeti.FreeGroup.card_monoidHom_freeGroup_fin_two_perm_fin_three`) making the quotient map
equivariant (`MonoidHom.ConjugacyClass.exists_hom_perm_lift_of_hom_outerAut`): a lift of the
action on sets always exists, and what fails is only that the based action is such a lift.

## Main results

* `TauCeti.Examples.OuterAutLift.exists_outerAut_hom_perm_lift`: the action of
  `TauCeti.OuterAut F₂` on `Rep(F₂, S₃)` lifts to `Hom(F₂, S₃)`.
-/

public section

namespace TauCeti.Examples.OuterAutLift

/-- **The outer action on `Rep(F₂, S₃)` lifts to `Hom(F₂, S₃)`** as an action on sets, although
the based action does not descend (`TauCeti.not_exists_outerAut_hom_perm_freeGroupSymThree`). -/
theorem exists_outerAut_hom_perm_lift :
    ∃ a : OuterAut (FreeGroup (Fin 2)) →* Equiv.Perm (FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)),
      ∀ φ ρ, (a φ ρ).conjugacyClass = φ • ρ.conjugacyClass :=
  MonoidHom.ConjugacyClass.exists_hom_perm_lift_of_hom_outerAut (MonoidHom.id _)

end TauCeti.Examples.OuterAutLift
