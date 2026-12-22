/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.Const
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.CategoryTheory.Whiskering

/-!
# Whiskering with constant functors

This file supplements `Mathlib.CategoryTheory.Functor.Const` with:
* `CategoryTheory.Functor.whiskerRight_const`: right-whiskering any natural transformation by a
  constant functor equals the identity.
* `CategoryTheory.Functor.whiskeringRightCompEvaluationConstIso`: natural isomorphism bundling
  `Functor.constComp J X F` in `F : C ⥤ D`.
* `CategoryTheory.Functor.prod'_const`: pairing a functor with a constant functor factors
  through the functor.
* `CategoryTheory.Limits.IsInitial.constEvaluationAdj`: if `i` is an initial object of `J`, the
  constant functor functor `C ⥤ (J ⥤ C)` is left adjoint to evaluation at `i`, so a natural
  transformation from a constant functor `X` to `F` is the same as a morphism `X ⟶ F.obj i`.
  Mathlib's `CategoryTheory.constantPresheafAdj`, evaluation of presheaves at a terminal object,
  is the case `J = Cᵒᵖ`.
* `CategoryTheory.Limits.IsInitial.constEvaluationHomLinearEquiv`: for an `R`-linear category `C`,
  the bijection of `CategoryTheory.Limits.IsInitial.constEvaluationAdj` is `R`-linear.
-/

public section

namespace CategoryTheory.Functor

universe v₁ v₂ v₃ u₁ u₂ u₃

/-- Right-whiskering any natural transformation `f : X ⟶ Y` by a constant functor
`(const C).obj B` is the identity natural transformation. -/
@[simp] lemma whiskerRight_const {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C]
    {D : Type u₃} [Category.{v₃} D] {X Y : J ⥤ C} (f : X ⟶ Y) (B : D) :
    whiskerRight f ((const C).obj B) = 𝟙 _ := by ext j; rfl

/-- Natural isomorphism bundling `Functor.constComp J X F` in `F : C ⥤ D`: evaluating
`whiskeringRight J C D` at `(const J).obj X` agrees naturally with evaluation at `X` followed by
`const J`. -/
def whiskeringRightCompEvaluationConstIso (J : Type u₁) [Category.{v₁} J]
    {C : Type u₂} [Category.{v₂} C] (D : Type u₃) [Category.{v₃} D] (X : C) :
    whiskeringRight J C D ⋙ (evaluation (J ⥤ C) (J ⥤ D)).obj ((const J).obj X) ≅
      (evaluation C D).obj X ⋙ const J :=
  NatIso.ofComponents (fun F ↦ constComp J X F) (fun _ ↦ by ext j; simp)

@[simp] lemma whiskeringRightCompEvaluationConstIso_hom_app (J : Type u₁) [Category.{v₁} J]
    {C : Type u₂} [Category.{v₂} C] (D : Type u₃) [Category.{v₃} D] (X : C) (F : C ⥤ D) :
    (whiskeringRightCompEvaluationConstIso J D X).hom.app F = (constComp J X F).hom := by
  simp [whiskeringRightCompEvaluationConstIso]

@[simp] lemma whiskeringRightCompEvaluationConstIso_inv_app (J : Type u₁) [Category.{v₁} J]
    {C : Type u₂} [Category.{v₂} C] (D : Type u₃) [Category.{v₃} D] (X : C) (F : C ⥤ D) :
    (whiskeringRightCompEvaluationConstIso J D X).inv.app F = (constComp J X F).inv := by
  simp [whiskeringRightCompEvaluationConstIso]

/-- Pairing a functor `F : C ⥤ D` with a constant functor factors through `F` followed by
pairing the identity on `D` with the same constant functor. -/
lemma prod'_const {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {E : Type u₃} [Category.{v₃} E] (F : C ⥤ D) (e : E) :
    F.prod' ((const C).obj e) = F ⋙ (𝟭 D).prod' ((const D).obj e) := by
  refine Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by simp

end CategoryTheory.Functor

namespace CategoryTheory.Limits.IsInitial

universe v₁ v₂ u₁ u₂

variable {J : Type u₁} [Category.{v₁} J] (C : Type u₂) [Category.{v₂} C] {i : J}
  (h : IsInitial i)

/-- If `i` is an initial object of `J`, the constant functor functor `C ⥤ (J ⥤ C)` is left
adjoint to evaluation at `i`. The counit at `F : J ⥤ C` is the natural transformation from the
constant functor at `F.obj i` to `F` whose component at `j` is `F.map` of the unique morphism
`i ⟶ j`. -/
def constEvaluationAdj : Functor.const J ⊣ (evaluation J C).obj i where
  unit := (Functor.constCompEvaluationObj C i).hom
  counit :=
    { app F :=
        { app j := F.map (h.to j)
          naturality j j' u := by
            dsimp
            rw [Category.id_comp, ← Functor.map_comp, h.hom_ext (h.to j ≫ u) (h.to j')] }
      naturality F G α := by ext j; simp }
  left_triangle_components X := by ext j; simp [Functor.constCompEvaluationObj]
  right_triangle_components F := by simp

/-- The unit of `IsInitial.constEvaluationAdj` is the identity. -/
@[simp]
theorem constEvaluationAdj_unit_app (X : C) :
    dsimp% (h.constEvaluationAdj C).unit.app X = 𝟙 X := by
  simp [constEvaluationAdj]

/-- The counit of `IsInitial.constEvaluationAdj` at `F` has component `F.map (h.to j)` at `j`. -/
@[simp]
theorem constEvaluationAdj_counit_app_app (F : J ⥤ C) (j : J) :
    dsimp% ((h.constEvaluationAdj C).counit.app F).app j = F.map (h.to j) := by
  simp [constEvaluationAdj]

variable {C}

/-- The bijection of `IsInitial.constEvaluationAdj` takes a natural transformation out of a
constant functor to its component at the initial object. -/
@[simp]
theorem constEvaluationAdj_homEquiv_apply {X : C} {F : J ⥤ C}
    (f : (Functor.const J).obj X ⟶ F) :
    dsimp% (h.constEvaluationAdj C).homEquiv X F f = f.app i := by
  simp [Adjunction.homEquiv_unit]

/-- The inverse bijection of `IsInitial.constEvaluationAdj` extends `g : X ⟶ F.obj i` to the
natural transformation with component `g ≫ F.map (h.to j)` at `j`. -/
@[simp]
theorem constEvaluationAdj_homEquiv_symm_apply_app {X : C} {F : J ⥤ C} (g : X ⟶ F.obj i)
    (j : J) :
    dsimp% (((h.constEvaluationAdj C).homEquiv X F).symm g).app j = g ≫ F.map (h.to j) := by
  simp [Adjunction.homEquiv_counit]

variable (R : Type*) [Semiring R] [Preadditive C] [Linear R C]

/-- For an `R`-linear category `C` and an initial object `i` of `J`, taking the component at `i`
is an `R`-linear bijection from natural transformations `(Functor.const J).obj X ⟶ F` to morphisms
`X ⟶ F.obj i`: the bijection of `CategoryTheory.Limits.IsInitial.constEvaluationAdj`. -/
def constEvaluationHomLinearEquiv (X : C) (F : J ⥤ C) :
    ((Functor.const J).obj X ⟶ F) ≃ₗ[R] (X ⟶ F.obj i) :=
  { (h.constEvaluationAdj C).homEquiv X F with
    map_add' _ _ := by simp
    map_smul' _ _ := by simp }

/-- `CategoryTheory.Limits.IsInitial.constEvaluationHomLinearEquiv` takes a natural
transformation out of a constant functor to its component at the initial object. -/
@[simp]
theorem constEvaluationHomLinearEquiv_apply {X : C} {F : J ⥤ C}
    (f : (Functor.const J).obj X ⟶ F) :
    h.constEvaluationHomLinearEquiv R X F f = f.app i := by
  simp [constEvaluationHomLinearEquiv]

/-- The inverse of `CategoryTheory.Limits.IsInitial.constEvaluationHomLinearEquiv` extends
`g : X ⟶ F.obj i` to the natural transformation with component `g ≫ F.map (h.to j)` at `j`. -/
@[simp]
theorem constEvaluationHomLinearEquiv_symm_apply_app {X : C} {F : J ⥤ C} (g : X ⟶ F.obj i)
    (j : J) :
    ((h.constEvaluationHomLinearEquiv R X F).symm g).app j = g ≫ F.map (h.to j) := by
  simp [constEvaluationHomLinearEquiv]

end CategoryTheory.Limits.IsInitial
