/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Internal endomorphism algebras of a monoidal action

If the functor sending `X` to `X ⊙ₗ m` has a right adjoint `R`, the internal
endomorphism object `R.obj m` is an algebra object. Its multiplication is the transpose
of two successive evaluations. Its unit is the transpose of the action unitor.
No braiding, rigidity, semisimplicity or simplicity of the tensor unit is required.
Existence of the right adjoint is a separate representability requirement.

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

/-- Evaluation of the internal endomorphism object at the acted-on object. -/
noncomputable def internalEndEval : R.obj m ⊙ₗ m ⟶ m :=
  adj.counit.app m

/-- Internal endomorphism evaluation is the counit of the representing adjunction. -/
theorem internalEndEval_eq_counit_app : internalEndEval adj = adj.counit.app m := by
  rfl

/-- The unit of the internal endomorphism object is the transposed action unitor. -/
noncomputable def internalEndOne : 𝟙_ C ⟶ R.obj m :=
  adj.homEquiv _ _ (λₗ m).hom

/-- Multiplication evaluates the right factor and then the left factor. -/
noncomputable def internalEndMul : R.obj m ⊗ R.obj m ⟶ R.obj m :=
  adj.homEquiv _ _ ((αₗ (R.obj m) (R.obj m) m).hom ≫
    R.obj m ⊴ₗ internalEndEval adj ≫ internalEndEval adj)

/-- Evaluating the transposed unit gives the action unitor. -/
@[simp] theorem internalEndOne_eval :
    internalEndOne adj ⊵ₗ m ≫ internalEndEval adj = (λₗ m).hom := by
  exact (adj.homEquiv _ _).symm_apply_apply _

/-- Evaluating the transposed product gives successive evaluations. -/
@[simp] theorem internalEndMul_eval :
    internalEndMul adj ⊵ₗ m ≫ internalEndEval adj =
      (αₗ (R.obj m) (R.obj m) m).hom ≫
        R.obj m ⊴ₗ internalEndEval adj ≫ internalEndEval adj := by
  exact (adj.homEquiv _ _).symm_apply_apply _

private theorem internalEndOne_mul :
    internalEndOne adj ▷ R.obj m ≫ internalEndMul adj = (λ_ (R.obj m)).hom := by
  apply (adj.homEquiv _ m).symm.injective
  change (internalEndOne adj ▷ R.obj m ≫ internalEndMul adj) ⊵ₗ m ≫ internalEndEval adj =
    (λ_ (R.obj m)).hom ⊵ₗ m ≫ internalEndEval adj
  simp only [comp_actionHomLeft, Category.assoc, internalEndMul_eval,
    whiskerRight_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, internalEndOne_eval, leftUnitor_actionHom]
  rw [Category.assoc, actionUnitIso_hom_naturality]

private theorem internalEndMul_one :
    R.obj m ◁ internalEndOne adj ≫ internalEndMul adj = (ρ_ (R.obj m)).hom := by
  apply (adj.homEquiv _ m).symm.injective
  change (R.obj m ◁ internalEndOne adj ≫ internalEndMul adj) ⊵ₗ m ≫ internalEndEval adj =
    (ρ_ (R.obj m)).hom ⊵ₗ m ≫ internalEndEval adj
  simp only [comp_actionHomLeft, Category.assoc, internalEndMul_eval,
    whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← actionHomRight_comp_assoc, internalEndOne_eval, rightUnitor_actionHom]
  simp only [Category.assoc]

private theorem internalEndMul_assoc :
    internalEndMul adj ▷ R.obj m ≫ internalEndMul adj =
      (α_ (R.obj m) (R.obj m) (R.obj m)).hom ≫
        R.obj m ◁ internalEndMul adj ≫ internalEndMul adj := by
  apply (adj.homEquiv _ m).symm.injective
  change (internalEndMul adj ▷ R.obj m ≫ internalEndMul adj) ⊵ₗ m ≫ internalEndEval adj =
    ((α_ (R.obj m) (R.obj m) (R.obj m)).hom ≫
      R.obj m ◁ internalEndMul adj ≫ internalEndMul adj) ⊵ₗ m ≫ internalEndEval adj
  simp only [comp_actionHomLeft, Category.assoc, internalEndMul_eval,
    whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc]
  rw [← action_exchange_assoc, internalEndMul_eval,
    ← actionHomRight_comp_assoc, internalEndMul_eval]
  simp only [actionHomRight_comp, Category.assoc]
  rw [associator_actionHom_assoc]
  have h := actionAssocIso_hom_naturality
    (𝟙 (R.obj m)) (𝟙 (R.obj m)) (internalEndEval adj)
  simp only [id_tensorHom_id, id_actionHom] at h
  rw [reassoc_of% h]

/-- The internal endomorphism object of a representable monoidal action is an algebra. -/
@[instance_reducible]
noncomputable def internalEndMonObj : MonObj (R.obj m) where
  one := internalEndOne adj
  mul := internalEndMul adj
  one_mul := internalEndOne_mul adj
  mul_one := internalEndMul_one adj
  mul_assoc := internalEndMul_assoc adj

/-- The unit of the internal endomorphism algebra is the transposed action unitor. -/
@[simp] theorem internalEndMonObj_one :
    (internalEndMonObj adj).one = internalEndOne adj := by
  rfl

/-- The multiplication of the internal endomorphism algebra is successive evaluation. -/
@[simp] theorem internalEndMonObj_mul :
    (internalEndMonObj adj).mul = internalEndMul adj := by
  rfl

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
