/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# The evaluation with an additional tensor factor

Let `X` be a closed object of a monoidal category. The evaluation `X ⊗ (X ⟶[C] A) ⟶ A` has a
version with an additional tensor factor on the left, `(M ⊗ X) ⊗ (X ⟶[C] A) ⟶ M ⊗ A`. This file
defines it and proves that it is natural in `M`, `A` and `X` and that it is the evaluation for
`M = 𝟙_ C`.

## Main definitions

* `CategoryTheory.MonoidalClosed.tensorEv`: the evaluation with an additional tensor factor.

## Main statements

* `CategoryTheory.MonoidalClosed.whiskerRight_comp_tensorEv`: naturality in the additional factor.
* `CategoryTheory.MonoidalClosed.whiskerLeft_ihom_map_comp_tensorEv`: naturality in the target.
* `CategoryTheory.MonoidalClosed.whiskerLeft_pre_app_comp_tensorEv`: naturality in the source.
* `CategoryTheory.MonoidalClosed.tensorEv_tensorUnit_comp_leftUnitor_hom`: the case of the unit.
-/

public section

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The evaluation with an additional tensor factor on the left,
`(M ⊗ X) ⊗ (X ⟶[C] A) ⟶ M ⊗ A`. -/
def tensorEv (M X A : C) [Closed X] : (M ⊗ X) ⊗ (ihom X).obj A ⟶ M ⊗ A :=
  (α_ M X ((ihom X).obj A)).hom ≫ M ◁ (ihom.ev X).app A

/-- The evaluation with an additional tensor factor is the associator followed by the evaluation. -/
theorem tensorEv_def (M X A : C) [Closed X] :
    tensorEv M X A = (α_ M X ((ihom X).obj A)).hom ≫ M ◁ (ihom.ev X).app A :=
  (rfl)

/-- The evaluation with an additional tensor factor is natural in this factor. -/
@[reassoc]
theorem whiskerRight_comp_tensorEv {M M' : C} (g : M ⟶ M') (X A : C) [Closed X] :
    (g ▷ X) ▷ (ihom X).obj A ≫ tensorEv M' X A = tensorEv M X A ≫ g ▷ A := by
  simp only [tensorEv_def, Category.assoc, associator_naturality_left_assoc]
  exact congrArg ((α_ M X ((ihom X).obj A)).hom ≫ ·) (whisker_exchange g ((ihom.ev X).app A)).symm

/-- The evaluation with an additional tensor factor is natural in the target `A`. -/
@[reassoc]
theorem whiskerLeft_ihom_map_comp_tensorEv (M X : C) [Closed X] {A A' : C} (φ : A ⟶ A') :
    (M ⊗ X) ◁ (ihom X).map φ ≫ tensorEv M X A' = tensorEv M X A ≫ M ◁ φ := by
  rw [tensorEv_def, tensorEv_def, associator_naturality_right_assoc, Category.assoc,
    ← whiskerLeft_comp, ← whiskerLeft_comp, ihom.ev_naturality]

/-- The evaluation with an additional tensor factor is natural in the source: a morphism
`f : X ⟶ X'` and precomposition with `f` are adjoint. -/
@[reassoc]
theorem whiskerLeft_pre_app_comp_tensorEv (M : C) {X X' : C} [Closed X] [Closed X'] (f : X ⟶ X')
    (A : C) :
    (M ⊗ X) ◁ (pre f).app A ≫ tensorEv M X A =
      (M ◁ f) ▷ (ihom X').obj A ≫ tensorEv M X' A := by
  rw [tensorEv_def, tensorEv_def, associator_naturality_right_assoc,
    associator_naturality_middle_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
    id_tensor_pre_app_comp_ev]

/-- For `M = 𝟙_ C` the evaluation with an additional tensor factor is the evaluation, up to the left
unitors. -/
@[reassoc]
theorem tensorEv_tensorUnit_comp_leftUnitor_hom (X A : C) [Closed X] :
    tensorEv (𝟙_ C) X A ≫ (λ_ A).hom = (λ_ X).hom ▷ (ihom X).obj A ≫ (ihom.ev X).app A := by
  rw [tensorEv_def, Category.assoc]
  refine (congrArg (_ ≫ ·) (leftUnitor_naturality ((ihom.ev X).app A))).trans ?_
  rw [← Category.assoc]
  exact congrArg (· ≫ _) ((Iso.eq_inv_comp _).1 (leftUnitor_tensor_hom X _))

end CategoryTheory.MonoidalClosed
