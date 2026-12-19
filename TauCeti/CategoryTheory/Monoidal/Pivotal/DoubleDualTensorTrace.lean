/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.SquaredNorm

/-!
# Tensor products and partial traces of double-dual morphisms

In a right rigid monoidal category, the double-dual trace of a morphism into the double
right dual of a tensor product is a nested loop. The tensor comparison of the double right
dual functor identifies its evaluation with the tensor product pairing. Closing one factor
gives a partial-trace formula for arbitrary morphisms, without a pivotal structure.
For a tensor of morphisms the trace is multiplicative when the unit endomorphism from the
right factor acts equally from the left and the right. This holds in a linear monoidal
category whose unit endomorphisms are scalars.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace TauCeti

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The double-dual tensor comparison replaces the chosen tensor dual with the tensor
product of its two right duals inside the trace. -/
theorem doubleDualTrace_comp_doubleRightDualFunctor_μ {X Y : C}
    (h : X ⊗ Y ⟶ (Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ) :
    doubleDualTrace (h ≫ μ (doubleRightDualFunctor C) X Y) =
      η_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ≫ h ▷ (Yᘁ ⊗ Xᘁ) ≫
        ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ) := by
  rw [doubleDualTrace_def, doubleRightDualFunctor_μ]
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, coevaluation_comp_whiskerLeft_rightDualTensorIso_hom_assoc,
    rightDualTensorIso_inv_whiskerRight_evaluation]

/-- Closing the right factor of an arbitrary tensor morphism gives its double-dual trace
as the double-dual trace of the resulting partial trace on the left factor. -/
theorem doubleDualTrace_tensorObj {X Y : C}
    (h : X ⊗ Y ⟶ (Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ) :
    doubleDualTrace (h ≫ μ (doubleRightDualFunctor C) X Y) =
      doubleDualTrace ((ρ_ X).inv ≫ X ◁ η_ Y Yᘁ ≫ (α_ X Y Yᘁ).inv ≫
        h ▷ Yᘁ ≫ (α_ ((Xᘁ : C)ᘁ) ((Yᘁ : C)ᘁ) Yᘁ).hom ≫
        ((Xᘁ : C)ᘁ) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ) ≫ (ρ_ ((Xᘁ : C)ᘁ)).hom) := by
  rw [doubleDualTrace_comp_doubleRightDualFunctor_μ, doubleDualTrace_def,
    CategoryTheory.ExactPairing.tensor_coevaluation,
    CategoryTheory.ExactPairing.tensor_evaluation]
  monoidal

/-- The double-dual trace of a tensor of morphisms is a nested trace: the trace of the
right factor acts on the double right dual of the left factor from the right. -/
theorem doubleDualTrace_tensorHom {X Y : C}
    (f : X ⟶ (Xᘁ : C)ᘁ) (g : Y ⟶ (Yᘁ : C)ᘁ) :
    doubleDualTrace ((f ⊗ₘ g) ≫ μ (doubleRightDualFunctor C) X Y) =
      doubleDualTrace (f ≫ (ρ_ ((Xᘁ : C)ᘁ)).inv ≫
        ((Xᘁ : C)ᘁ) ◁ doubleDualTrace g ≫ (ρ_ ((Xᘁ : C)ᘁ)).hom) := by
  rw [doubleDualTrace_comp_doubleRightDualFunctor_μ]
  refine ExactPairing.coevaluation_tensorHom_whiskerRight_evaluation f g |>.trans ?_
  rw [doubleDualTrace_def, doubleDualTrace_def]

/-- The trace of a tensor is multiplicative if the trace of the right factor acts from
both sides in the same way on the double right dual of the left factor. -/
theorem doubleDualTrace_tensorHom_eq_comp {X Y : C}
    (f : X ⟶ (Xᘁ : C)ᘁ) (g : Y ⟶ (Yᘁ : C)ᘁ)
    (h : (λ_ ((Xᘁ : C)ᘁ)).inv ≫ doubleDualTrace g ▷ ((Xᘁ : C)ᘁ) ≫
      (λ_ ((Xᘁ : C)ᘁ)).hom =
        (ρ_ ((Xᘁ : C)ᘁ)).inv ≫ ((Xᘁ : C)ᘁ) ◁ doubleDualTrace g ≫
          (ρ_ ((Xᘁ : C)ᘁ)).hom) :
    doubleDualTrace ((f ⊗ₘ g) ≫ μ (doubleRightDualFunctor C) X Y) =
      doubleDualTrace f ≫ doubleDualTrace g := by
  rw [doubleDualTrace_tensorHom, ← h, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, leftUnitor_naturality,
    doubleDualTrace_scalar_whiskerRight_comp, scalar_comm]

/-- In a linear monoidal category whose unit endomorphisms are scalars, double-dual
traces of tensor products are multiplicative. -/
theorem doubleDualTrace_tensorHom_eq_comp_of_surjective
    {R : Type w} [CommSemiring R] [Preadditive C] [MonoidalPreadditive C]
    [Linear R C] [MonoidalLinear R C]
    (h : Function.Surjective (algebraMap R (End (𝟙_ C))))
    {X Y : C} (f : X ⟶ (Xᘁ : C)ᘁ) (g : Y ⟶ (Yᘁ : C)ᘁ) :
    doubleDualTrace ((f ⊗ₘ g) ≫ μ (doubleRightDualFunctor C) X Y) =
      doubleDualTrace f ≫ doubleDualTrace g :=
  doubleDualTrace_tensorHom_eq_comp f g
    (leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom_of_surjective h _ _)

end TauCeti
