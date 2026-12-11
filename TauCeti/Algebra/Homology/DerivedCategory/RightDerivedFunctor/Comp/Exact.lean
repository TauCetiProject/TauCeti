/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
public import TauCeti.Algebra.Homology.HomotopyCategory.Functor

/-!
# Exact postcomposition of unbounded right derived functors

For additive functors `F : C ⥤ D` and `G : D ⥤ E`, with `G` exact, the total right derived
functor of `F ⋙ G` is `RF ⋙ G.mapDerivedCategory`. Only `C` needs K-injective replacements:
the same replacement computes both sides, since applying `G` commutes with localization.
In particular, `F` need not preserve K-injective complexes.

This comparison allows restriction of a total direct image to an open subset of its target.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory Limits TauCeti

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasDerivedCategory.{w₁} C]
  [HasKInjectiveResolutions C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasDerivedCategory.{w₂} D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasDerivedCategory.{w₃} E]
  (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Exact postcomposition commutes with the unbounded right derived functor, without requiring
`F` to preserve K-injective complexes. -/
def rightDerivedFunctorCompMapDerivedCategoryIso :
    (F ⋙ G).rightDerivedFunctor ≅ F.rightDerivedFunctor ⋙ G.mapDerivedCategory :=
  (F ⋙ G).rightDerivedFunctorIsoKInjectiveReplacement ≪≫
    isoWhiskerLeft (kInjectiveReplacement C)
      (isoWhiskerRight (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).symm Qh ≪≫
        associator _ _ _ ≪≫
        isoWhiskerLeft (F.mapHomotopyCategory (.up ℤ)) G.mapDerivedCategoryFactorsh.symm ≪≫
        (associator _ _ _).symm) ≪≫
    (associator _ _ _).symm ≪≫
    isoWhiskerRight F.rightDerivedFunctorIsoKInjectiveReplacement.symm G.mapDerivedCategory

/-- On objects of the homotopy category, exact postcomposition carries the comparison into the
right derived functor to the comparison for the composite. -/
@[reassoc]
lemma comp_rightDerivedFunctorCompMapDerivedCategoryIso_hom_app
    (K : HomotopyCategory C (.up ℤ)) :
    (F ⋙ G).rightDerivedFunctorUnith.app K ≫
        (F.rightDerivedFunctorCompMapDerivedCategoryIso G).hom.app (Qh.obj K) =
      Qh.map ((mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app K) ≫
        G.mapDerivedCategoryFactorsh.inv.app ((F.mapHomotopyCategory (.up ℤ)).obj K) ≫
          G.mapDerivedCategory.map (F.rightDerivedFunctorUnith.app K) := by
  simp only [rightDerivedFunctorCompMapDerivedCategoryIso, Iso.trans_hom,
    isoWhiskerLeft_hom, isoWhiskerRight_hom, NatTrans.comp_app, whiskerLeft_app,
    whiskerRight_app, Iso.symm_hom, associator_hom_app, associator_inv_app,
    Category.comp_id, Category.id_comp, rightDerivedFunctorUnith_app,
    Category.assoc, Iso.inv_hom_id_app_assoc, Functor.map_comp]
  have h := G.mapDerivedCategoryFactorsh.inv.naturality
    ((F.mapHomotopyCategory (.up ℤ)).map ((kInjectiveReplacementAdjunction C).unit.app K))
  dsimp only [Functor.comp_map] at h
  rw [← reassoc_of% h, ← Qh.map_comp_assoc, ← Qh.map_comp_assoc]
  congr 1
  exact Qh.congr_map
    ((mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv.naturality
      ((kInjectiveReplacementAdjunction C).unit.app K))

/-- The inverse exact-postcomposition comparison is compatible with the maps into right
derived images. -/
@[reassoc]
lemma comp_rightDerivedFunctorCompMapDerivedCategoryIso_inv_app
    (K : HomotopyCategory C (.up ℤ)) :
    G.mapDerivedCategory.map (F.rightDerivedFunctorUnith.app K) ≫
        (F.rightDerivedFunctorCompMapDerivedCategoryIso G).inv.app (Qh.obj K) =
      G.mapDerivedCategoryFactorsh.hom.app ((F.mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K) ≫
          (F ⋙ G).rightDerivedFunctorUnith.app K := by
  rw [← cancel_mono ((F.rightDerivedFunctorCompMapDerivedCategoryIso G).hom.app (Qh.obj K))]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [comp_rightDerivedFunctorCompMapDerivedCategoryIso_hom_app]
  simp [← Qh.map_comp_assoc]

end CategoryTheory.Functor
