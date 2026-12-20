/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Evaluation and units of represented internal Homs

A supplied right adjoint to the fixed-object action functor represents internal Homs.
Its counit is evaluation, natural in the target. Evaluation detects equality of
morphisms into an internal Hom. The transpose of the action unitor is the internal
endomorphism unit. No rigidity, braiding or semisimplicity is required.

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

/-- Morphisms into a represented internal Hom agree when their evaluations agree. -/
theorem internalHom_hom_ext {X : C} {n : M} {f g : X ⟶ R.obj n}
    (h : f ⊵ₗ m ≫ internalHomEval adj n = g ⊵ₗ m ≫ internalHomEval adj n) : f = g := by
  apply (adj.homEquiv X n).symm.injective
  simp only [Adjunction.homEquiv_counit, ← internalHomEval_eq_counit_app]
  -- actionRight evaluates a morphism by acting on the fixed represented object.
  change f ⊵ₗ m ≫ internalHomEval adj n = g ⊵ₗ m ≫ internalHomEval adj n
  exact h

/-- Evaluation after the representing adjunction unit is the identity. -/
lemma internalHom_unit_eval (X : C) :
    adj.unit.app X ⊵ₗ m ≫ internalHomEval adj (X ⊙ₗ m) = 𝟙 (X ⊙ₗ m) := by
  rw [internalHomEval_eq_counit_app]
  exact adj.homEquiv_symm_unit X

/-- The unit of the internal endomorphism object is the transposed action unitor. -/
noncomputable def internalEndOne : 𝟙_ C ⟶ R.obj m :=
  adj.homEquiv _ _ (λₗ m).hom

/-- Evaluating the transposed unit gives the action unitor. -/
@[simp] theorem internalEndOne_eval :
    internalEndOne adj ⊵ₗ m ≫ internalHomEval adj m = (λₗ m).hom := by
  exact (adj.homEquiv _ _).symm_apply_apply _

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
