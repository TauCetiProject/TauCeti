/-
Copyright 2026 The Formal Conjectures Authors.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Exact composition of bounded below right derived functors

Exact functors induce functors on bounded below derived categories. Exact postcomposition
commutes with deriving. Exact precomposition commutes with deriving when the functor
preserves injectives. These comparisons use the universal property of the native bounded
below right derived functor.

Portions adapted from Paul-Lez/HodgeConjecture, PR 184, commit
8e2c6e031559b77a70734c30de60f6df95fc7eba,
`HodgeConjecture/Mathlib/Algebra/Homology/DerivedCategory/ExactFunctorPlus.lean`
and `HodgeConjecture/Lemmas/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusExact.lean`.
The restriction uses Tau Ceti’s t-exactness instance and the comparison proofs use the native
current bounded below right derivability structure.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor induces a functor between bounded below derived categories. -/
def mapDerivedCategoryPlus : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D :=
  (DerivedCategory.TStructure.t (C := D)).plus.lift
    (DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory) (by
      intro K
      obtain ⟨n, hK⟩ := K.property
      have : (DerivedCategory.Plus.ι.obj K).IsGE n := hK
      exact ⟨n, F.mapDerivedCategory.isGE_obj DerivedCategory.TStructure.t
        DerivedCategory.TStructure.t _ n⟩)

/-- After inclusion, the bounded below functor agrees with the original derived functor. -/
def mapDerivedCategoryPlusCompιIso :
    F.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.ι ≅
      DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory :=
  (DerivedCategory.TStructure.t (C := D)).plus.liftCompιIso _ _

/-- The functor induced by an exact functor on bounded below derived categories
agrees with the map of bounded below homotopy categories after localization. -/
def mapDerivedCategoryPlusFactorsh :
    DerivedCategory.Plus.Qh ⋙ F.mapDerivedCategoryPlus ≅
      F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh :=
  ((DerivedCategory.TStructure.t (C := D)).plus.fullyFaithfulι.whiskeringRight _).preimageIso
    (show (DerivedCategory.Plus.Qh ⋙ F.mapDerivedCategoryPlus) ⋙ DerivedCategory.Plus.ι ≅
      (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙ DerivedCategory.Plus.ι from
      associator _ _ _ ≪≫
      isoWhiskerLeft _ F.mapDerivedCategoryPlusCompιIso ≪≫
      (associator _ _ _).symm ≪≫
      isoWhiskerRight (DerivedCategory.Plus.QhCompιIsoιCompQh C) _ ≪≫
      associator _ _ _ ≪≫ isoWhiskerLeft _ F.mapDerivedCategoryFactorsh ≪≫
      (associator _ _ _).symm ≪≫
      isoWhiskerRight F.mapHomotopyCategoryPlusCompι.symm _ ≪≫
      associator _ _ _ ≪≫
      isoWhiskerLeft _ (DerivedCategory.Plus.QhCompιIsoιCompQh D).symm ≪≫
      (associator _ _ _).symm)

/-- An exact functor induces an additive functor on bounded below derived categories. -/
instance : F.mapDerivedCategoryPlus.Additive := by
  let : (F.mapDerivedCategoryPlus ⋙ DerivedCategory.Plus.ι).Additive :=
    Functor.additive_of_iso
      F.mapDerivedCategoryPlusCompιIso.symm
  exact Functor.additive_of_comp_faithful _ DerivedCategory.Plus.ι

section Composition

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- The unit exhibiting exact postcomposition as a right derived functor. -/
def rightDerivedFunctorPlusMapDerivedCategoryPlusUnit
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A] :
    G.mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ (G.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus) :=
  whiskerLeft _ F.mapDerivedCategoryPlusFactorsh.inv ≫
    (associator _ _ _).inv ≫ whiskerRight G.rightDerivedFunctorPlusUnith _ ≫
      (associator _ _ _).hom

/-- Exact postcomposition of a bounded below right derived functor is right derived. -/
instance (G : A ⥤ C) [G.Additive] [EnoughInjectives A] :
    (G.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus).IsRightDerivedFunctor
      (F.rightDerivedFunctorPlusMapDerivedCategoryPlusUnit G)
      (HomotopyCategory.Plus.quasiIso A) :=
  (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso _
    (fun K ↦ by
      dsimp [rightDerivedFunctorPlusMapDerivedCategoryPlusUnit]
      infer_instance)

/-- The unit exhibiting precomposition by an exact injective-preserving functor
as a right derived functor. -/
def mapDerivedCategoryPlusRightDerivedFunctorPlusUnit
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D] :
    F.mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ (F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus) :=
  whiskerLeft _ G.rightDerivedFunctorPlusUnith ≫
    (associator _ _ _).inv ≫ whiskerRight F.mapDerivedCategoryPlusFactorsh.inv _ ≫
      (associator _ _ _).hom

/-- Precomposition by an exact injective-preserving functor computes the corresponding
right derived functor. -/
instance [EnoughInjectives C] [F.PreservesInjectiveObjects]
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D] :
    (F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnit G)
      (HomotopyCategory.Plus.quasiIso C) :=
  (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso _
    (fun K ↦ by
      dsimp [mapDerivedCategoryPlusRightDerivedFunctorPlusUnit]
      let X := F.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K)
      have : ∀ n : ℤ, Injective (X.obj.as.X n) := fun n ↦
        F.injective_obj_of_injective (K.obj.as.X n).property
      have : IsIso (G.rightDerivedFunctorPlusUnith.app X) := inferInstance
      infer_instance)

/-- Exact postcomposition commutes with the bounded below right derived functor. -/
def rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A] :
    (G ⋙ F).rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus :=
  Functor.rightDerivedNatIso _ _ (G ⋙ F).rightDerivedFunctorPlusUnith
    (F.rightDerivedFunctorPlusMapDerivedCategoryPlusUnit G) (HomotopyCategory.Plus.quasiIso A)
    (isoWhiskerRight (mapHomotopyCategoryPlusCompIso (Iso.refl (G ⋙ F))).symm _ ≪≫
      associator _ _ _)

/-- Exact precomposition commutes with the bounded below right derived functor when it
preserves injective objects. -/
def mapDerivedCategoryPlusCompRightDerivedFunctorPlusIso
    [EnoughInjectives C] [F.PreservesInjectiveObjects] (G : D ⥤ B) [G.Additive] [EnoughInjectives D] :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatIso _ _ (F ⋙ G).rightDerivedFunctorPlusUnith
    (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnit G) (HomotopyCategory.Plus.quasiIso C)
    (isoWhiskerRight (mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).symm _ ≪≫
      associator _ _ _)

/-- An isomorphism between two composites, where one side ends with an exact functor and
the other begins with an exact injective-preserving functor, yields a comparison of the
corresponding composites of bounded below right derived functors. -/
def rightDerivedFunctorPlusCompIso
    {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A]
    (P : A ⥤ E) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [P.PreservesInjectiveObjects] (H : E ⥤ D) [H.Additive] [EnoughInjectives E]
    (e : G ⋙ F ≅ P ⋙ H) :
    G.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus ≅
      P.mapDerivedCategoryPlus ⋙ H.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatIso _ _
    (F.rightDerivedFunctorPlusMapDerivedCategoryPlusUnit G)
    (P.mapDerivedCategoryPlusRightDerivedFunctorPlusUnit H) (HomotopyCategory.Plus.quasiIso A)
    ((associator _ _ _).symm ≪≫ isoWhiskerRight
      (mapHomotopyCategoryPlusCompIso e ≪≫
        (mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ H))).symm) _ ≪≫ associator _ _ _)

/-- The exact-square comparison intertwines the two units of the right derived functors. -/
@[reassoc]
lemma rightDerivedFunctorPlusCompIso_hom_fac
    {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A]
    (P : A ⥤ E) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [P.PreservesInjectiveObjects] (H : E ⥤ D) [H.Additive] [EnoughInjectives E]
    (e : G ⋙ F ≅ P ⋙ H) :
    F.rightDerivedFunctorPlusMapDerivedCategoryPlusUnit G ≫
        whiskerLeft DerivedCategory.Plus.Qh (F.rightDerivedFunctorPlusCompIso G P H e).hom =
      ((associator _ _ _).symm ≪≫ isoWhiskerRight
        (mapHomotopyCategoryPlusCompIso e ≪≫
          (mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ H))).symm) _ ≪≫
        associator _ _ _).hom ≫ P.mapDerivedCategoryPlusRightDerivedFunctorPlusUnit H :=
  Functor.rightDerivedNatTrans_fac _ _ _ _ (HomotopyCategory.Plus.quasiIso A) _

end Composition

end CategoryTheory.Functor
