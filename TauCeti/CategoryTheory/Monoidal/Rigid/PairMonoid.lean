/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalHom.End
public import TauCeti.CategoryTheory.Monoidal.Mon.Rescale
public import TauCeti.CategoryTheory.Monoidal.Rigid.Rescale
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

/-!
# The monoid object of an exact pairing

For an exact pairing of `X` with `Y`, the object `X ⊗ Y` is a monoid object, the internal
endomorphism object of `X`: its unit is the coevaluation, and its multiplication
`(X ⊗ Y) ⊗ (X ⊗ Y) ⟶ X ⊗ Y` evaluates the two inner factors.

## Main declarations

* `CategoryTheory.ExactPairing.actionAdjunction`: the adjunction exhibiting `X ⊗ Y` as the internal
  endomorphism object of `X`, with evaluation computed in
  `CategoryTheory.ExactPairing.internalHomEval_actionAdjunction`.
* `CategoryTheory.ExactPairing.monObj`: the monoid structure on `X ⊗ Y`, equal to the internal
  endomorphism algebra by `CategoryTheory.ExactPairing.monObj_eq_internalEndMonObj`.
* `CategoryTheory.ExactPairing.mon`: the monoid object `X ⊗ Y`, bundled.
* `CategoryTheory.ExactPairing.rescale_monObj`: in a linear category, rescaling the pairing by `c`
  rescales the monoid object by `c`.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonObj

namespace CategoryTheory.ExactPairing

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}

/-- The adjunction of an exact pairing, for the action of `C` on itself by tensoring on the left:
the functor `Z ↦ Z ⊙ₗ X` is by definition tensoring on the right with `X`, so this is
`CategoryTheory.tensorRightAdjunction`. It makes `X ⊗ Y` the internal endomorphism object of `X`. -/
noncomputable def actionAdjunction (_P : ExactPairing X Y) :
    MonoidalLeftAction.actionRight C X ⊣ tensorRight Y :=
  tensorRightAdjunction X Y

/-- For the action of `C` on itself, evaluating the internal Hom object `Z ⊗ Y` from `X` to `Z` at
`X` is evaluating the pairing. -/
theorem internalHomEval_actionAdjunction (P : ExactPairing X Y) (Z : C) :
    MonoidalLeftAction.internalHomEval P.actionAdjunction Z =
      (α_ Z Y X).hom ≫ Z ◁ ε_ X Y ≫ (ρ_ Z).hom := by
  rw [MonoidalLeftAction.internalHomEval_eq_counit_app]
  simp [actionAdjunction, tensorRightAdjunction, tensorRightHomEquiv]

/-- The monoid structure on `X ⊗ Y` for an exact pairing of `X` with `Y`: the internal endomorphism
algebra of `X`, for the action of `C` on itself by tensoring on the left. The unit is the
coevaluation and the multiplication evaluates the two inner factors.

This is not an instance, since `X ⊗ Y` may carry another monoid structure, for instance the
product of monoid structures on `X` and `Y`. -/
@[instance_reducible]
noncomputable def monObj (P : ExactPairing X Y) : MonObj (X ⊗ Y) :=
  MonoidalLeftAction.internalEndMonObj P.actionAdjunction

/-- The monoid object of an exact pairing is the internal endomorphism algebra of `X`. -/
theorem monObj_eq_internalEndMonObj (P : ExactPairing X Y) :
    P.monObj = MonoidalLeftAction.internalEndMonObj P.actionAdjunction := (rfl)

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
    selfLeftAction_actionHomRight, selfLeftAction_actionObj, Functor.flip_obj_obj,
    curriedTensor_obj_obj]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ ((Y ⊗ X) ◁ ε_ X Y ≫ ε_ X Y ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The monoid object `X ⊗ Y` of an exact pairing, `CategoryTheory.ExactPairing.monObj`, as an
object of `Mon C`. -/
@[expose, implicit_reducible, simps]
noncomputable def mon (P : ExactPairing X Y) : Mon C where
  X := X ⊗ Y
  mon := P.monObj

/-- The monoid object of an exact pairing rescaled by `c` is the rescaled monoid object. -/
@[simp]
theorem rescale_monObj [Preadditive C] [MonoidalPreadditive C] {R : Type*} [Semiring R]
    [Linear R C] [MonoidalLinear R C] (P : ExactPairing X Y) (c : Rˣ) :
    (P.rescale c).monObj = P.monObj.rescale c := by
  ext
  simp [monObj_mul]

end CategoryTheory.ExactPairing
