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

An exact square induces a square on derived categories by passing its natural transformation
to the derived categories and inserting the composition comparisons. This respects pasting
and changes of boundary functors.
-/

public noncomputable section

open CategoryTheory Limits DerivedCategory

universe w₁ w₂ w₃ w₄

namespace CategoryTheory.Functor

section Naturality

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} C]
  {F F' : A ⥤ B} {G G' : B ⥤ C}
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F'.Additive] [PreservesFiniteLimits F'] [PreservesFiniteColimits F']
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']

/-- On a cochain complex, the comparison for composition is the composite of the two
termwise identifications. -/
@[reassoc]
theorem mapDerivedCategoryCompIso_hom_app_Q_obj_comp_factors_hom (F : A ⥤ B) (G : B ⥤ C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (K : CochainComplex A ℤ) :
    (mapDerivedCategoryCompIso F G).hom.app (Q.obj K) ≫
      (F ⋙ G).mapDerivedCategoryFactors.hom.app K =
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  have h := mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj_assoc F G
    (𝟙 (F ⋙ G)) K ((F ⋙ G).mapDerivedCategoryFactors.hom.app K)
  rw [NatTrans.mapDerivedCategory_id, NatTrans.id_app, Category.id_comp,
    NatTrans.mapHomologicalComplex_id, NatTrans.id_app] at h
  rw [Iso.inv_hom_id_app] at h
  dsimp only [Functor.comp_obj] at h
  rw [Category.comp_id] at h
  have hId := (Q (C := C)).map_id (((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj K)
  rw [hId] at h
  -- The termwise composite and the composite of the termwise functors have the same objects.
  erw [Category.comp_id] at h
  exact h

/-- The composition comparison for exact derived functors is natural in the first functor. -/
@[reassoc]
theorem mapDerivedCategoryCompIso_hom_naturality_left (τ : F ⟶ F') (G : B ⥤ C)
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] :
    (mapDerivedCategoryCompIso F G).hom ≫ (whiskerRight τ G).mapDerivedCategory =
      whiskerRight τ.mapDerivedCategory G.mapDerivedCategory ≫
        (mapDerivedCategoryCompIso F' G).hom := by
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ)) fun K ↦ ?_
  simp only [NatTrans.comp_app, whiskerRight_app]
  rw [mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj]
  rw [← cancel_mono ((F' ⋙ G).mapDerivedCategoryFactors.hom.app K)]
  simp only [Category.assoc, mapDerivedCategoryCompIso_hom_app_Q_obj_comp_factors_hom]
  rw [NatTrans.mapDerivedCategory_app_Q_obj]
  rw [Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id, ← G.mapDerivedCategory.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  rw [Category.comp_id, G.mapDerivedCategory.map_comp, Category.assoc,
    mapDerivedCategoryFactors_hom_naturality]
  rfl

/-- The composition comparison for exact derived functors is natural in the second functor. -/
@[reassoc]
theorem mapDerivedCategoryCompIso_hom_naturality_right (F : A ⥤ B)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] (τ : G ⟶ G') :
    (mapDerivedCategoryCompIso F G).hom ≫ (whiskerLeft F τ).mapDerivedCategory =
      whiskerLeft F.mapDerivedCategory τ.mapDerivedCategory ≫
        (mapDerivedCategoryCompIso F G').hom := by
  refine Localization.natTrans_ext Q (HomologicalComplex.quasiIso A (.up ℤ)) fun K ↦ ?_
  simp only [NatTrans.comp_app, whiskerLeft_app]
  rw [mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategory_app_Q_obj]
  rw [← cancel_mono ((F ⋙ G').mapDerivedCategoryFactors.hom.app K)]
  simp only [Category.assoc, mapDerivedCategoryCompIso_hom_app_Q_obj_comp_factors_hom]
  rw [← τ.mapDerivedCategory.naturality_assoc]
  dsimp only [Functor.comp_obj]
  rw [NatTrans.mapDerivedCategory_app_Q_obj]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  dsimp only [Functor.comp_obj]
  simp only [Category.comp_id]
  rfl

end Naturality

section Associativity

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} C]
  [HasDerivedCategory.{w₄} D]
  (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D)
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- The associator of exact functors induces the associator of their derived functors,
via the composition comparisons. -/
@[reassoc]
theorem mapDerivedCategoryCompIso_hom_assoc :
    whiskerRight (mapDerivedCategoryCompIso F G).hom H.mapDerivedCategory ≫
      (mapDerivedCategoryCompIso (F ⋙ G) H).hom ≫ (associator F G H).hom.mapDerivedCategory =
    (associator F.mapDerivedCategory G.mapDerivedCategory H.mapDerivedCategory).hom ≫
      whiskerLeft F.mapDerivedCategory (mapDerivedCategoryCompIso G H).hom ≫
      (mapDerivedCategoryCompIso F (G ⋙ H)).hom := by
  simpa using mapDerivedCategoryCompIso_associativity F G H (𝟙 (F ⋙ G))
    (associator F G H).hom (𝟙 (G ⋙ H)) (𝟙 (F ⋙ G ⋙ H)) (by simp)

/-- The inverse associator of exact functors induces the inverse associator on derived
categories, via the composition comparisons. -/
@[reassoc]
theorem mapDerivedCategoryCompIso_hom_assoc_inv :
    (mapDerivedCategoryCompIso F (G ⋙ H)).hom ≫ (associator F G H).inv.mapDerivedCategory =
    whiskerLeft F.mapDerivedCategory (mapDerivedCategoryCompIso G H).inv ≫
      (associator F.mapDerivedCategory G.mapDerivedCategory H.mapDerivedCategory).inv ≫
      whiskerRight (mapDerivedCategoryCompIso F G).hom H.mapDerivedCategory ≫
      (mapDerivedCategoryCompIso (F ⋙ G) H).hom := by
  rw [← cancel_epi (whiskerLeft F.mapDerivedCategory (mapDerivedCategoryCompIso G H).hom),
    ← cancel_mono ((NatIso.mapDerivedCategory (associator F G H)).hom)]
  simp only [Category.assoc]
  rw [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id', Category.id_comp]
  simp only [NatIso.mapDerivedCategory_hom, mapDerivedCategoryCompIso_hom_assoc,
    Iso.inv_hom_id_assoc, ← NatTrans.mapDerivedCategory_comp, Iso.inv_hom_id,
    NatTrans.mapDerivedCategory_id, Category.comp_id]

end Associativity

end CategoryTheory.Functor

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

variable {T' : B ⥤ E} {R' : E ⥤ F} {S' : D ⥤ F}
  [T'.Additive] [PreservesFiniteLimits T'] [PreservesFiniteColimits T']
  [R'.Additive] [PreservesFiniteLimits R'] [PreservesFiniteColimits R']
  [S'.Additive] [PreservesFiniteLimits S'] [PreservesFiniteColimits S']

/-- Passing to derived categories respects horizontal pasting of exact squares, using the
composition comparisons for the outer horizontal edges. -/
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
