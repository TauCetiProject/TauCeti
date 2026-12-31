/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Functoriality
public import Mathlib.CategoryTheory.Functor.TwoSquare

/-!
# Squares of exact functors on derived categories

A square of exact functors induces a square on derived categories by passing its natural
transformation to the derived categories and inserting the composition comparisons. This is
compatible with horizontal pasting and with changing the top and bottom functors along natural
transformations.
-/

public noncomputable section

open CategoryTheory Limits DerivedCategory

universe w₁ w₂ w₃ w₄

namespace CategoryTheory.TwoSquare

open CategoryTheory.Functor

universe w₅ w₆

variable {A B C D E F : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* E] [Category* F]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D] [Abelian E] [Abelian F]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} C]
  [HasDerivedCategory.{w₄} D] [HasDerivedCategory.{w₅} E] [HasDerivedCategory.{w₆} F]
  {T : A ⥤ B} {L : A ⥤ C} {R : B ⥤ D} {S : C ⥤ D}
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]

/-- A square of exact functors induces a square of their functors on derived categories. -/
def mapDerivedCategory (α : TwoSquare T L R S) :
    TwoSquare T.mapDerivedCategory L.mapDerivedCategory R.mapDerivedCategory S.mapDerivedCategory :=
  (mapDerivedCategoryCompIso T R).hom ≫ NatTrans.mapDerivedCategory α ≫
    (mapDerivedCategoryCompIso L S).inv

/-- The induced square is obtained by inserting the two composition comparisons. -/
theorem mapDerivedCategory_def (α : TwoSquare T L R S) :
    α.mapDerivedCategory =
      (mapDerivedCategoryCompIso T R).hom ≫ NatTrans.mapDerivedCategory α ≫
        (mapDerivedCategoryCompIso L S).inv :=
  (rfl)

/-- Deriving a square commutes with precomposition along its top edge. -/
theorem mapDerivedCategory_whiskerTop {T₀ : A ⥤ B}
    [T₀.Additive] [PreservesFiniteLimits T₀] [PreservesFiniteColimits T₀]
    (α : TwoSquare T L R S) (τ : T₀ ⟶ T) :
    (α.whiskerTop τ).mapDerivedCategory = α.mapDerivedCategory.whiskerTop τ.mapDerivedCategory := by
  simp only [mapDerivedCategory, TwoSquare.whiskerTop, NatTrans.mapDerivedCategory_comp,
    Category.assoc, mapDerivedCategoryCompIso_hom_naturality_left_assoc]

/-- Deriving a square commutes with postcomposition along its bottom edge. -/
theorem mapDerivedCategory_whiskerBottom {S₀ : C ⥤ D}
    [S₀.Additive] [PreservesFiniteLimits S₀] [PreservesFiniteColimits S₀]
    (α : TwoSquare T L R S) (τ : S ⟶ S₀) :
    (α.whiskerBottom τ).mapDerivedCategory =
      α.mapDerivedCategory.whiskerBottom τ.mapDerivedCategory := by
  rw [← cancel_mono (mapDerivedCategoryCompIso L S₀).hom]
  simp only [mapDerivedCategory, TwoSquare.whiskerBottom, NatTrans.mapDerivedCategory_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← mapDerivedCategoryCompIso_hom_naturality_right, Iso.inv_hom_id_assoc]

/-- On a complex concentrated in one degree, the derived square is induced by the
ordinary square, via the single-complex comparisons on the four edges. -/
@[reassoc]
theorem mapDerivedCategory_app_singleFunctor_obj (α : TwoSquare T L R S) (X : A) (n : ℤ) :
    α.mapDerivedCategory.app ((singleFunctor A n).obj X) ≫
        S.mapDerivedCategory.map ((L.mapDerivedCategorySingleFunctor n).hom.app X) ≫
        (S.mapDerivedCategorySingleFunctor n).hom.app (L.obj X) =
      R.mapDerivedCategory.map ((T.mapDerivedCategorySingleFunctor n).hom.app X) ≫
        (R.mapDerivedCategorySingleFunctor n).hom.app (T.obj X) ≫
        (singleFunctor D n).map (α.app X) := by
  simp only [mapDerivedCategory_def, NatTrans.comp_app, Category.assoc,
    ← mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategorySingleFunctor_hom_app,
    Iso.inv_hom_id_app_assoc, NatTrans.mapDerivedCategory_app_singleFunctor_obj_assoc]
  simp [mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategorySingleFunctor_hom_app_assoc]

variable {T' : B ⥤ E} {R' : E ⥤ F} {S' : D ⥤ F}
  [T'.Additive] [PreservesFiniteLimits T'] [PreservesFiniteColimits T']
  [R'.Additive] [PreservesFiniteLimits R'] [PreservesFiniteColimits R']
  [S'.Additive] [PreservesFiniteLimits S'] [PreservesFiniteColimits S']

/-- Passing to derived categories respects horizontal pasting of squares of exact functors, using
the composition comparisons for the outer horizontal edges. -/
theorem mapDerivedCategory_hComp (α : TwoSquare T L R S) (β : TwoSquare T' R R' S') :
    (α.hComp β).mapDerivedCategory =
      ((α.mapDerivedCategory.hComp β.mapDerivedCategory).whiskerTop
        (mapDerivedCategoryCompIso T T').inv).whiskerBottom
        (mapDerivedCategoryCompIso S S').hom := by
  rw [← cancel_epi (whiskerRight (mapDerivedCategoryCompIso T T').hom R'.mapDerivedCategory),
    ← cancel_mono (mapDerivedCategoryCompIso L (S ⋙ S')).hom]
  simp only [mapDerivedCategory, hComp, TwoSquare.whiskerTop, TwoSquare.whiskerBottom,
    NatTrans.mapDerivedCategory_comp, Category.assoc]
  rw [← whiskerRight_comp_assoc, Iso.hom_inv_id, whiskerRight_id', Category.id_comp]
  simp only [Iso.inv_hom_id, Category.comp_id]
  rw [mapDerivedCategoryCompIso_hom_assoc_assoc,
    mapDerivedCategoryCompIso_hom_naturality_right_assoc,
    mapDerivedCategoryCompIso_hom_assoc_inv_assoc,
    mapDerivedCategoryCompIso_hom_naturality_left_assoc,
    ← mapDerivedCategoryCompIso_hom_assoc L S S']
  simp only [whiskerLeft_comp, whiskerRight_comp, Category.assoc]
  rw [← whiskerRight_comp_assoc (mapDerivedCategoryCompIso L S).inv
    (mapDerivedCategoryCompIso L S).hom, Iso.inv_hom_id, whiskerRight_id', Category.id_comp]

end CategoryTheory.TwoSquare
