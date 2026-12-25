/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Reversing an exact pairing in a pivotal category

In a pivotal category every exact pairing `p : ExactPairing X Y`, which makes `Y` a right dual of
`X`, can be reversed: `TauCeti.pivotalFlip p : ExactPairing Y X` makes `Y` a left dual of `X`. It is
the pivotal pairing of `Xᘁ` and `X`, transported along the comparison `Y ≅ Xᘁ` of right duals of
`X`. Reversing the canonical pairing of `X` and `Xᘁ` gives the pivotal pairing, and reversing twice
gives back the original pairing.

The comparison `X ≅ Yᘁ` defined by the reversed pairing is the pivotal isomorphism of `X` followed
by the dual of the comparison `Y ≅ Xᘁ`.

## Main declarations

* `TauCeti.pivotalFlip`: the reversed pairing;
* `TauCeti.pivotalFlip_evaluation` and `TauCeti.pivotalFlip_coevaluation`: its evaluation and
  coevaluation;
* `TauCeti.pivotalFlip_exact`: the canonical pairing reverses to the pivotal pairing;
* `TauCeti.rightDualIso_pivotalFlip_hom`: the comparison `X ≅ Yᘁ` of the reversed pairing;
* `TauCeti.pivotalFlip_pivotalFlip`: reversing twice is the identity.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- The exact pairing of `Y` and `X` obtained from an exact pairing of `X` and `Y` in a pivotal
category: the pivotal pairing of `Xᘁ` and `X`, transported along the comparison `Y ≅ Xᘁ`. -/
@[instance_reducible]
noncomputable def pivotalFlip {X Y : C} (p : ExactPairing X Y) : ExactPairing Y X :=
  @exactPairingCongrLeft C _ _ Y Xᘁ X (pivotalExactPairing X) (rightDualIso p HasRightDual.exact)

/-- The evaluation of the reversed pairing is that of the pivotal pairing, after the comparison
`Y ≅ Xᘁ`. -/
theorem pivotalFlip_evaluation {X Y : C} (p : ExactPairing X Y) :
    @evaluation C _ _ Y X (pivotalFlip p) =
      X ◁ (rightDualIso p HasRightDual.exact).hom ≫
        @evaluation C _ _ Xᘁ X (pivotalExactPairing X) :=
  @exactPairingCongrLeft_evaluation C _ _ _ _ _ (pivotalExactPairing X) _

/-- The coevaluation of the reversed pairing is that of the pivotal pairing, followed by the
comparison `Xᘁ ≅ Y`. -/
theorem pivotalFlip_coevaluation {X Y : C} (p : ExactPairing X Y) :
    @coevaluation C _ _ Y X (pivotalFlip p) =
      @coevaluation C _ _ Xᘁ X (pivotalExactPairing X) ≫
        (rightDualIso p HasRightDual.exact).inv ▷ X :=
  @exactPairingCongrLeft_coevaluation C _ _ _ _ _ (pivotalExactPairing X) _

/-- Reversing the canonical pairing of `X` and `Xᘁ` gives the pivotal pairing. -/
@[simp]
theorem pivotalFlip_exact (X : C) :
    pivotalFlip (HasRightDual.exact : ExactPairing X Xᘁ) = pivotalExactPairing X :=
  ExactPairing.ext_of_evaluation_eq _ _ (by simp [pivotalFlip_evaluation])

/-- The comparison `X ≅ Yᘁ` of right duals of `Y` defined by the reversed pairing is the pivotal
isomorphism of `X`, followed by the dual of the comparison `Y ≅ Xᘁ`. -/
theorem rightDualIso_pivotalFlip_hom {X Y : C} (p : ExactPairing X Y) :
    (rightDualIso (pivotalFlip p) HasRightDual.exact).hom =
      (pivotalIsoApp X).hom ≫ ((rightDualIso p HasRightDual.exact).hom)ᘁ := by
  refine rightHom_ext (X := Y) (Y := Yᘁ) ?_
  rw [rightDualIso_hom_whiskerRight_evaluation, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation, pivotalFlip_evaluation, pivotalExactPairing_evaluation,
    whisker_exchange_assoc]

/-- Reversing an exact pairing twice gives back the original pairing. -/
@[simp]
theorem pivotalFlip_pivotalFlip {X Y : C} (p : ExactPairing X Y) :
    pivotalFlip (pivotalFlip p) = p := by
  refine ExactPairing.ext_of_evaluation_eq _ _ ?_
  let d := (rightDualIso p (HasRightDual.exact : ExactPairing X Xᘁ)).hom
  rw [pivotalFlip_evaluation, rightDualIso_pivotalFlip_hom, pivotalExactPairing_evaluation]
  calc
    _ = Y ◁ (pivotalIsoApp X).hom ≫ (Y ◁ dᘁ ≫ (pivotalIsoApp Y).hom ▷ (Yᘁ : C)) ≫
        ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) := by
      simp only [d, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = Y ◁ (pivotalIsoApp X).hom ≫ (pivotalIsoApp Y).hom ▷ ((Xᘁ : C)ᘁ : C) ≫
        dᘁᘁ ▷ ((Xᘁ : C)ᘁ : C) ≫ ε_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) := by
      rw [whisker_exchange, Category.assoc, rightAdjointMate_comp_evaluation]
    _ = d ▷ X ≫ ((pivotalIsoApp (Xᘁ : C)).hom ⊗ₘ (pivotalIsoApp X).hom) ≫
        ε_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ : C) := by
      rw [← comp_whiskerRight_assoc, ← pivotalIsoApp_hom_naturality, comp_whiskerRight_assoc,
        whisker_exchange_assoc, whisker_exchange_assoc, tensorHom_def, Category.assoc]
    _ = d ▷ X ≫ ε_ X Xᘁ := by rw [pivotalIsoApp_tensorHom_comp_evaluation]
    _ = _ := rightDualIso_hom_whiskerRight_evaluation _ _

end TauCeti
