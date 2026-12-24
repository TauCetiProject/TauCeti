/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.End
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# The monoid object of an exact pairing

For an exact pairing of `X` with `Y`, the object `X ⊗ Y` is a monoid object, the internal
endomorphism object of `X`: its unit is the coevaluation, and its multiplication
`(X ⊗ Y) ⊗ (X ⊗ Y) ⟶ X ⊗ Y` evaluates the two inner factors.

## Main declarations

* `CategoryTheory.ExactPairing.monObj`: the monoid structure on `X ⊗ Y`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}

/-- The adjunction of an exact pairing, for the action of `C` on itself by tensoring on the left:
the functor `Z ↦ Z ⊙ₗ X` is by definition tensoring on the right with `X`. -/
private noncomputable def actionAdjunction (_P : ExactPairing X Y) :
    MonoidalLeftAction.actionRight C X ⊣ tensorRight Y :=
  tensorRightAdjunction X Y

/-- Evaluation at `X` of the internal endomorphisms `X ⊗ Y` is the evaluation of the pairing. -/
private theorem internalHomEval_actionAdjunction (P : ExactPairing X Y) :
    MonoidalLeftAction.internalHomEval P.actionAdjunction X =
      (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom := by
  rw [MonoidalLeftAction.internalHomEval_eq_counit_app]
  change (tensorRightAdjunction X Y).counit.app X = _
  simp [tensorRightAdjunction, tensorRightHomEquiv]

/-- The monoid structure on `X ⊗ Y` for an exact pairing of `X` with `Y`: the internal endomorphism
algebra of `X`, for the action of `C` on itself by tensoring on the left. The unit is the
coevaluation and the multiplication evaluates the two inner factors.

This is not an instance, since `X ⊗ Y` may carry another monoid structure, for instance the
product of monoid structures on `X` and `Y`. -/
@[instance_reducible]
noncomputable def monObj (P : ExactPairing X Y) : MonObj (X ⊗ Y) :=
  MonoidalLeftAction.internalEndMonObj P.actionAdjunction

/-- The unit of the monoid object of an exact pairing is the coevaluation. -/
@[simp] theorem monObj_one (P : ExactPairing X Y) : P.monObj.one = η_ X Y := by
  refine (MonoidalLeftAction.internalEndMonObj_one P.actionAdjunction).trans ?_
  refine MonoidalLeftAction.internalHom_hom_ext P.actionAdjunction ?_
  rw [MonoidalLeftAction.internalEndOne_eval, internalHomEval_actionAdjunction]
  simp

/-- The multiplication of the monoid object of an exact pairing evaluates the inner factors. -/
theorem monObj_mul (P : ExactPairing X Y) : P.monObj.mul =
    (α_ X Y (X ⊗ Y)).hom ≫ X ◁ ((α_ Y X Y).inv ≫ ε_ X Y ▷ Y ≫ (λ_ Y).hom) := by
  refine (MonoidalLeftAction.internalEndMonObj_mul P.actionAdjunction).trans ?_
  refine MonoidalLeftAction.internalHom_hom_ext P.actionAdjunction ?_
  rw [MonoidalLeftAction.internalHomComp_eval, internalHomEval_actionAdjunction]
  simp only [selfLeftAction_actionAssocIso, selfLeftAction_actionHomLeft,
    selfLeftAction_actionHomRight, selfLeftAction_actionObj]
  -- The internal endomorphism object `(tensorRight Y).obj X` is `X ⊗ Y`.
  change (α_ (X ⊗ Y) (X ⊗ Y) X).hom ≫ (X ⊗ Y) ◁ ((α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom) ≫
    (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = _
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((Y ⊗ X) ◁ ε_ X Y ≫ ε_ X Y ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end CategoryTheory.ExactPairing
