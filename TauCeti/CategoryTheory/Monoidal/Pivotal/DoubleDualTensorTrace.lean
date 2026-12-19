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
For inverse double-dual morphisms, closing the left factor gives the corresponding left
partial trace on the right factor. Their tensor traces are multiplicative under the analogous
unit-action condition, in particular when the unit endomorphisms are scalars.
For arbitrary tensor morphisms, the double-dual map transports through the fourth-dual
inverse tensor comparison. Applying arbitrary fourth-dual comparison morphisms on the factors
then gives the corresponding left partial-trace identity; tensor factors need not be simple.
-/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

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

/-- The inverse double-dual tensor comparison replaces the chosen tensor dual by the
tensor product pairing inside the inverse double-dual trace. -/
theorem doubleDualTrace_rightAdjointMate_doubleRightDualFunctor_δ_comp {X Y : C}
    (h : (Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ ⟶ X ⊗ Y) :
    doubleDualTrace ((δ (doubleRightDualFunctor C) X Y ≫ h)ᘁ) =
      η_ (Yᘁ ⊗ Xᘁ) ((Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ) ≫
        (Yᘁ ⊗ Xᘁ) ◁ h ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := by
  -- The inverse comparison uses functor-object aliases; give it concrete right-dual objects.
  let d : ((X ⊗ Y)ᘁ : C)ᘁ ⟶ (Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ :=
    δ (doubleRightDualFunctor C) X Y
  have hd : d = (rightDualTensorIso X Y).invᘁ ≫ (rightDualTensorIso Yᘁ Xᘁ).hom := by
    have hh := doubleRightDualFunctor_δ C X Y
    -- Fold the chosen inverse tensor comparison into the typed local map d.
    change d = (rightDualTensorIso X Y).invᘁ ≫ (rightDualTensorIso Yᘁ Xᘁ).hom at hh
    exact hh
  -- Unfold d only at the trace argument, fixing its concrete double-right-dual source.
  change doubleDualTrace ((d ≫ h)ᘁ) = _
  rw [hd, doubleDualTrace_rightAdjointMate]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [coevaluation_comp_rightAdjointMate_assoc, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, coevaluation_comp_whiskerLeft_rightDualTensorIso_hom_assoc,
    rightDualTensorIso_inv_whiskerRight_evaluation]

/-- The inverse double-dual trace of an arbitrary tensor morphism is obtained by closing
the left factor first, giving a left partial trace on the right factor. -/
theorem doubleDualTrace_rightAdjointMate_tensorObj {X Y : C}
    (h : (Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ ⟶ X ⊗ Y) :
    doubleDualTrace ((δ (doubleRightDualFunctor C) X Y ≫ h)ᘁ) =
      doubleDualTrace (((λ_ ((Yᘁ : C)ᘁ)).inv ≫
        η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ▷ ((Yᘁ : C)ᘁ) ≫
        (α_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ((Yᘁ : C)ᘁ)).hom ≫ (Xᘁ : C) ◁ h ≫
        (α_ (Xᘁ : C) X Y).inv ≫ ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom)ᘁ) := by
  rw [doubleDualTrace_rightAdjointMate_doubleRightDualFunctor_δ_comp,
    doubleDualTrace_rightAdjointMate, CategoryTheory.ExactPairing.tensor_coevaluation,
    CategoryTheory.ExactPairing.tensor_evaluation]
  monoidal

/-- The inverse double-dual trace of a tensor of morphisms is a nested inverse trace:
the trace of the left factor acts on the double right dual of the right factor from the left. -/
theorem doubleDualTrace_rightAdjointMate_tensorHom {X Y : C}
    (f : (Xᘁ : C)ᘁ ⟶ X) (g : (Yᘁ : C)ᘁ ⟶ Y) :
    doubleDualTrace ((δ (doubleRightDualFunctor C) X Y ≫ (f ⊗ₘ g))ᘁ) =
      doubleDualTrace (((λ_ ((Yᘁ : C)ᘁ)).inv ≫
        doubleDualTrace (fᘁ) ▷ ((Yᘁ : C)ᘁ : C) ≫ (λ_ ((Yᘁ : C)ᘁ)).hom ≫ g)ᘁ) := by
  -- The tensor morphism writes the functor-object aliases as concrete iterated duals.
  erw [doubleDualTrace_rightAdjointMate_doubleRightDualFunctor_δ_comp]
  refine (ExactPairing.coevaluation_whiskerLeft_tensorHom_evaluation f g).trans ?_
  rw [doubleDualTrace_rightAdjointMate, doubleDualTrace_rightAdjointMate]

/-- Inverse double-dual tensor traces are multiplicative if the left-factor trace acts
equally from both sides on the double right dual of the right factor. -/
theorem doubleDualTrace_rightAdjointMate_tensorHom_eq_comp {X Y : C}
    (f : (Xᘁ : C)ᘁ ⟶ X) (g : (Yᘁ : C)ᘁ ⟶ Y)
    (h : (λ_ ((Yᘁ : C)ᘁ)).inv ≫ doubleDualTrace (fᘁ) ▷ ((Yᘁ : C)ᘁ : C) ≫
      (λ_ ((Yᘁ : C)ᘁ)).hom =
        (ρ_ ((Yᘁ : C)ᘁ)).inv ≫ ((Yᘁ : C)ᘁ) ◁ doubleDualTrace (fᘁ) ≫
          (ρ_ ((Yᘁ : C)ᘁ)).hom) :
    doubleDualTrace ((δ (doubleRightDualFunctor C) X Y ≫ (f ⊗ₘ g))ᘁ) =
      doubleDualTrace (fᘁ) ≫ doubleDualTrace (gᘁ) := by
  -- Unfold the functor-object aliases of the tensor morphism for the trace equation.
  erw [doubleDualTrace_rightAdjointMate_tensorHom]
  rw [reassoc_of% h, ← rightUnitor_naturality, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc,
    doubleDualTrace_rightAdjointMate_comp_whiskerLeft_scalar, scalar_comm]

/-- In a linear monoidal category whose unit endomorphisms are scalars, inverse double-dual
traces of tensor products are multiplicative. -/
theorem doubleDualTrace_rightAdjointMate_tensorHom_eq_comp_of_surjective
    {R : Type w} [CommSemiring R] [Preadditive C] [MonoidalPreadditive C]
    [Linear R C] [MonoidalLinear R C]
    (h : Function.Surjective (algebraMap R (End (𝟙_ C))))
    {X Y : C} (f : (Xᘁ : C)ᘁ ⟶ X) (g : (Yᘁ : C)ᘁ ⟶ Y) :
    doubleDualTrace ((δ (doubleRightDualFunctor C) X Y ≫ (f ⊗ₘ g))ᘁ) =
      doubleDualTrace (fᘁ) ≫ doubleDualTrace (gᘁ) :=
  doubleDualTrace_rightAdjointMate_tensorHom_eq_comp f g
    (leftUnitor_inv_scalar_whiskerRight_leftUnitor_hom_of_surjective h _ _)

/-- Transport the double dual of an arbitrary tensor morphism through the fourth-dual
inverse tensor comparison, before applying arbitrary comparison morphisms on the factors. -/
theorem doubleDualTrace_rightAdjointMate_comp_fourthDual_δ {X Y : C}
    (h : X ⊗ Y ⟶ (Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ)
    (a : (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ ⟶ X)
    (b : (((Yᘁ : C)ᘁ : C)ᘁ : C)ᘁ ⟶ Y) :
    doubleDualTrace (((h ≫ μ (doubleRightDualFunctor C) X Y)ᘁᘁ ≫
      δ (doubleRightDualFunctor C ⋙ doubleRightDualFunctor C) X Y ≫ (a ⊗ₘ b))ᘁ) =
      doubleDualTrace ((hᘁᘁ ≫ δ (doubleRightDualFunctor C) ((Xᘁ : C)ᘁ)
        ((Yᘁ : C)ᘁ) ≫ (a ⊗ₘ b))ᘁ) := by
  let D := doubleRightDualFunctor C
  let h' : X ⊗ Y ⟶ D.obj X ⊗ D.obj Y := h
  have ht : D.map (h' ≫ μ D X Y) ≫ δ (D ⋙ D) X Y =
      D.map h' ≫ δ D (D.obj X) (D.obj Y) := by
    rw [Functor.map_comp, Functor.OplaxMonoidal.comp_δ]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  -- Rewrite the functor maps before identifying their concrete iterated dual objects.
  erw [doubleRightDualFunctor_map, doubleRightDualFunctor_map] at ht
  -- The two expanded maps have precisely the concrete iterated-dual endpoints of h.
  change (h ≫ μ D X Y)ᘁᘁ ≫ δ (D ⋙ D) X Y =
    hᘁᘁ ≫ δ D ((Xᘁ : C)ᘁ) ((Yᘁ : C)ᘁ) at ht
  have he : (h ≫ μ D X Y)ᘁᘁ ≫ δ (D ⋙ D) X Y ≫ (a ⊗ₘ b) =
      hᘁᘁ ≫ δ D ((Xᘁ : C)ᘁ) ((Yᘁ : C)ᘁ) ≫ (a ⊗ₘ b) := by
    -- The tensor comparison retains functor-object aliases in this concrete equation.
    erw [← Category.assoc, ht, Category.assoc]
    -- Only the local abbreviation D and its nested functor objects remain to unfold.
    rfl
  exact congrArg (fun z : ((X ⊗ Y)ᘁ : C)ᘁ ⟶ X ⊗ Y ↦
    doubleDualTrace (rightAdjointMate z)) he

/-- The trace of the fourth-dual tensor candidate for an arbitrary tensor morphism is
its left partial trace after transporting its double dual and the two factor comparisons. -/
theorem doubleDualTrace_rightAdjointMate_fourthDual_tensorObj {X Y : C}
    (h : X ⊗ Y ⟶ (Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ)
    (a : (((Xᘁ : C)ᘁ : C)ᘁ : C)ᘁ ⟶ X)
    (b : (((Yᘁ : C)ᘁ : C)ᘁ : C)ᘁ ⟶ Y) :
    doubleDualTrace (((h ≫ μ (doubleRightDualFunctor C) X Y)ᘁᘁ ≫
      δ (doubleRightDualFunctor C ⋙ doubleRightDualFunctor C) X Y ≫ (a ⊗ₘ b))ᘁ) =
      doubleDualTrace (((λ_ ((Yᘁ : C)ᘁ)).inv ≫
        η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ▷ ((Yᘁ : C)ᘁ) ≫
        (α_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ((Yᘁ : C)ᘁ)).hom ≫ (Xᘁ : C) ◁
          (μ (doubleRightDualFunctor C) X Y ≫ hᘁᘁ ≫
            δ (doubleRightDualFunctor C) ((Xᘁ : C)ᘁ) ((Yᘁ : C)ᘁ) ≫ (a ⊗ₘ b)) ≫
        (α_ (Xᘁ : C) X Y).inv ≫ ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom)ᘁ) := by
  let D := doubleRightDualFunctor C
  let q : (Xᘁ : C)ᘁ ⊗ (Yᘁ : C)ᘁ ⟶ X ⊗ Y :=
    μ D X Y ≫ hᘁᘁ ≫ δ D ((Xᘁ : C)ᘁ) ((Yᘁ : C)ᘁ) ≫ (a ⊗ₘ b)
  have hq : δ D X Y ≫ q =
      hᘁᘁ ≫ δ D ((Xᘁ : C)ᘁ) ((Yᘁ : C)ᘁ) ≫ (a ⊗ₘ b) := by
    dsimp only [q]
    -- The comparison uses opaque functor objects rather than concrete iterated duals.
    erw [Functor.Monoidal.δ_μ_assoc]
    -- Only the local abbreviation D and its nested functor objects remain to unfold.
    rfl
  rw [doubleDualTrace_rightAdjointMate_comp_fourthDual_δ]
  -- Fold q into the partial-trace expression; its explicit type identifies the
  -- double-dual functor carriers with the iterated right duals in the statement.
  change doubleDualTrace ((hᘁᘁ ≫ δ D ((Xᘁ : C)ᘁ) ((Yᘁ : C)ᘁ) ≫ (a ⊗ₘ b))ᘁ) =
    doubleDualTrace (((λ_ ((Yᘁ : C)ᘁ)).inv ≫
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ▷ ((Yᘁ : C)ᘁ) ≫
      (α_ (Xᘁ : C) ((Xᘁ : C)ᘁ) ((Yᘁ : C)ᘁ)).hom ≫ (Xᘁ : C) ◁ q ≫
      (α_ (Xᘁ : C) X Y).inv ≫ ε_ X Xᘁ ▷ Y ≫ (λ_ Y).hom)ᘁ)
  rw [← hq]
  exact doubleDualTrace_rightAdjointMate_tensorObj q

end TauCeti
