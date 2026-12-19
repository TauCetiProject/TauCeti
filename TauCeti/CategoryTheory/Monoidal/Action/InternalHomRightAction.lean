/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Action.InternalEnd

/-!
# The internal-Hom right action of an internal endomorphism algebra

For an adjunction between a fixed-object action functor and `R`, the internal-Hom
object `R.obj n` has a right action of the internal endomorphism algebra `R.obj m`.
The action transposes evaluation after the evaluation of the internal endomorphism.
No braiding, rigidity or semisimplicity is required.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §7.9, Exercise 7.9.9.
-/

public section

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]
  {m : M} {R : M ⥤ C} (adj : actionRight C m ⊣ R)

/-- Evaluation of the represented internal-Hom object. -/
noncomputable def internalHomEval (n : M) : R.obj n ⊙ₗ m ⟶ n :=
  adj.counit.app n

/-- Represented internal-Hom evaluation is the counit of the action adjunction. -/
theorem internalHomEval_eq_counit_app (n : M) :
    internalHomEval adj n = adj.counit.app n := by
  rfl

/-- Evaluation is natural in the target of the internal-Hom object. -/
@[reassoc] theorem internalHomEval_naturality {n n' : M} (f : n ⟶ n') :
    R.map f ⊵ₗ m ≫ internalHomEval adj n' = internalHomEval adj n ≫ f := by
  exact adj.counit.naturality f

/-- The right action of internal endomorphisms on an internal-Hom object. -/
noncomputable def internalHomRightAction (n : M) : R.obj n ⊗ R.obj m ⟶ R.obj n :=
  adj.homEquiv _ _ ((αₗ (R.obj n) (R.obj m) m).hom ≫
    R.obj n ⊴ₗ internalEndEval adj ≫ internalHomEval adj n)

/-- Evaluating the right action first evaluates the internal endomorphism. -/
@[simp] theorem internalHomRightAction_eval (n : M) :
    internalHomRightAction adj n ⊵ₗ m ≫ internalHomEval adj n =
      (αₗ (R.obj n) (R.obj m) m).hom ≫
        R.obj n ⊴ₗ internalEndEval adj ≫ internalHomEval adj n := by
  exact (adj.homEquiv _ _).symm_apply_apply _

/-- The unit of the internal endomorphism algebra acts as the right unitor. -/
@[reassoc] theorem internalHomRightAction_one (n : M) :
    R.obj n ◁ internalEndOne adj ≫ internalHomRightAction adj n =
      (ρ_ (R.obj n)).hom := by
  apply (adj.homEquiv _ n).symm.injective
  change (R.obj n ◁ internalEndOne adj ≫ internalHomRightAction adj n) ⊵ₗ m ≫
      internalHomEval adj n = (ρ_ (R.obj n)).hom ⊵ₗ m ≫ internalHomEval adj n
  simp only [comp_actionHomLeft, Category.assoc, internalHomRightAction_eval,
    whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, internalEndOne_eval, rightUnitor_actionHom]
  simp only [Category.assoc]

/-- Successive right actions agree with multiplication of internal endomorphisms. -/
@[reassoc] theorem internalHomRightAction_assoc (n : M) :
    internalHomRightAction adj n ▷ R.obj m ≫ internalHomRightAction adj n =
      (α_ (R.obj n) (R.obj m) (R.obj m)).hom ≫
        R.obj n ◁ internalEndMul adj ≫ internalHomRightAction adj n := by
  apply (adj.homEquiv _ n).symm.injective
  change (internalHomRightAction adj n ▷ R.obj m ≫ internalHomRightAction adj n) ⊵ₗ m ≫
      internalHomEval adj n =
    ((α_ (R.obj n) (R.obj m) (R.obj m)).hom ≫
      R.obj n ◁ internalEndMul adj ≫ internalHomRightAction adj n) ⊵ₗ m ≫ internalHomEval adj n
  simp only [comp_actionHomLeft, Category.assoc, internalHomRightAction_eval,
    whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, internalHomRightAction_eval,
    ← actionHomRight_comp_assoc, internalEndMul_eval]
  simp only [actionHomRight_comp, Category.assoc]
  rw [associator_actionHom_assoc]
  have h := actionAssocIso_hom_naturality
    (𝟙 (R.obj n)) (𝟙 (R.obj m)) (internalEndEval adj)
  simp only [id_tensorHom_id, id_actionHom] at h
  rw [reassoc_of% h]

/-- Right-module associativity in the orientation with the inverse associator. -/
@[reassoc] theorem internalHomRightAction_mul (n : M) :
    R.obj n ◁ internalEndMul adj ≫ internalHomRightAction adj n =
      (α_ (R.obj n) (R.obj m) (R.obj m)).inv ≫
        internalHomRightAction adj n ▷ R.obj m ≫ internalHomRightAction adj n := by
  rw [Iso.eq_inv_comp]
  exact (internalHomRightAction_assoc adj n).symm

/-- Target morphisms commute with the right action of internal endomorphisms. -/
@[reassoc] theorem internalHomRightAction_naturality {n n' : M} (f : n ⟶ n') :
    internalHomRightAction adj n ≫ R.map f =
      (R.map f ⊗ₘ 𝟙 (R.obj m)) ≫ internalHomRightAction adj n' := by
  apply (adj.homEquiv _ n').symm.injective
  change (internalHomRightAction adj n ≫ R.map f) ⊵ₗ m ≫ internalHomEval adj n' =
    ((R.map f ⊗ₘ 𝟙 (R.obj m)) ≫ internalHomRightAction adj n') ⊵ₗ m ≫
      internalHomEval adj n'
  simp only [comp_actionHomLeft, Category.assoc, internalHomEval_naturality,
    internalHomRightAction_eval, tensorHom_def, whiskerLeft_id, Category.comp_id,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, internalHomEval_naturality]
  simpa only [Category.assoc] using
    congrArg (fun g => g ≫ f) (internalHomRightAction_eval adj n)

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
