/-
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

Exact postcomposition commutes with taking the bounded below right derived functor. Exact
precomposition also commutes with it when the composition unit exhibits a right derived
functor, in particular when the exact functor preserves injective objects. An isomorphism
between two such composites induces an isomorphism between the two
composites of derived functors (`CategoryTheory.Functor.rightDerivedFunctorPlusCompIso`). This
isomorphism is compatible with the units from the homotopy-category functors to their derived
functors (`CategoryTheory.Functor.rightDerivedFunctorPlusCompIso_hom_fac`). In particular,
this compares derived global sections across an exact change of coefficients preserving
injective sheaves.

Portions adapted from Paul-Lez/HodgeConjecture, PR 184, commit
8e2c6e031559b77a70734c30de60f6df95fc7eba,
`HodgeConjecture/Mathlib/Algebra/Homology/DerivedCategory/ExactFunctorPlus.lean`
and `HodgeConjecture/Lemmas/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlusExact.lean`.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

section Composition

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- The unit exhibiting exact postcomposition as a right derived functor. -/
def rightDerivedFunctorPlusMapDerivedCategoryPlusUnith
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A] :
    G.mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ (G.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus) :=
  whiskerLeft _ F.mapDerivedCategoryPlusFactorsh.inv ≫
    (associator _ _ _).inv ≫ whiskerRight G.rightDerivedFunctorPlusUnith _ ≫
      (associator _ _ _).hom

/-- The postcomposition unit applies the exact derived functor to the original unit,
after identifying the two localized homotopy-category functors. -/
@[simp]
lemma rightDerivedFunctorPlusMapDerivedCategoryPlusUnith_app
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A] (K : HomotopyCategory.Plus A) :
    (F.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith G).app K =
      F.mapDerivedCategoryPlusFactorsh.inv.app (G.mapHomotopyCategoryPlus.obj K) ≫
        F.mapDerivedCategoryPlus.map (G.rightDerivedFunctorPlusUnith.app K) := by
  simp [rightDerivedFunctorPlusMapDerivedCategoryPlusUnith]

/-- Exact postcomposition of a bounded below right derived functor is right derived. -/
instance (G : A ⥤ C) [G.Additive] [EnoughInjectives A] :
    (G.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus).IsRightDerivedFunctor
      (F.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith G)
      (HomotopyCategory.Plus.quasiIso A) :=
  (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso _
    (fun K ↦ by
      dsimp [rightDerivedFunctorPlusMapDerivedCategoryPlusUnith]
      infer_instance)

/-- The comparison unit for exact precomposition of a bounded below right derived functor. -/
def mapDerivedCategoryPlusRightDerivedFunctorPlusUnith
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D] :
    F.mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ (F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus) :=
  whiskerLeft _ G.rightDerivedFunctorPlusUnith ≫
    (associator _ _ _).inv ≫ whiskerRight F.mapDerivedCategoryPlusFactorsh.inv _ ≫
      (associator _ _ _).hom

/-- The precomposition unit is the unit evaluated on the image of the homotopy-category
object, followed by the derived functor applied to the exact comparison. -/
@[simp]
lemma mapDerivedCategoryPlusRightDerivedFunctorPlusUnith_app
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D] (K : HomotopyCategory.Plus C) :
    (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G).app K =
      G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.mapDerivedCategoryPlusFactorsh.inv.app K) := by
  simp [mapDerivedCategoryPlusRightDerivedFunctorPlusUnith]

/-- Precomposition by an exact injective-preserving functor computes the corresponding
right derived functor. -/
instance [EnoughInjectives C] [F.PreservesInjectiveObjects]
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D] :
    (F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G)
      (HomotopyCategory.Plus.quasiIso C) :=
  (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso _
    (fun K ↦ by
      dsimp [mapDerivedCategoryPlusRightDerivedFunctorPlusUnith]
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
    (F.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith G) (HomotopyCategory.Plus.quasiIso A)
    (isoWhiskerRight (mapHomotopyCategoryPlusCompIso (Iso.refl (G ⋙ F))).symm _ ≪≫
      associator _ _ _)

/-- The postcomposition comparison intertwines the native derived unit and the unit
of the exact postcomposition. -/
@[reassoc (attr := simp)]
lemma rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso_hom_fac
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A] :
    (G ⋙ F).rightDerivedFunctorPlusUnith ≫
        whiskerLeft DerivedCategory.Plus.Qh
          (F.rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso G).hom =
      (isoWhiskerRight (mapHomotopyCategoryPlusCompIso (Iso.refl (G ⋙ F))).symm _ ≪≫
        associator _ _ _).hom ≫ F.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith G :=
  Functor.rightDerivedNatTrans_fac _ _ _ _ (HomotopyCategory.Plus.quasiIso A) _

/-- The component formula for the unit compatibility of the postcomposition comparison. -/
@[reassoc (attr := simp)]
lemma rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso_hom_fac_app
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A] (K : HomotopyCategory.Plus A) :
    (G ⋙ F).rightDerivedFunctorPlusUnith.app K ≫
        (F.rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso G).hom.app
          (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusCompIso (Iso.refl (G ⋙ F))).inv.app K) ≫
        (F.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith G).app K := by
  simpa only [NatTrans.comp_app, whiskerLeft_app, Iso.trans_hom, Iso.symm_hom,
    isoWhiskerRight_hom, whiskerRight_app, associator_hom_app, Category.comp_id] using
    congr($(F.rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso_hom_fac G).app K)

/-- Exact precomposition commutes with the bounded below right derived functor when its
composition unit exhibits a right derived functor. -/
def mapDerivedCategoryPlusCompRightDerivedFunctorPlusIso
    [EnoughInjectives C]
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D]
    [(F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G) (HomotopyCategory.Plus.quasiIso C)] :
    (F ⋙ G).rightDerivedFunctorPlus ≅ F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatIso _ _ (F ⋙ G).rightDerivedFunctorPlusUnith
    (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G) (HomotopyCategory.Plus.quasiIso C)
    (isoWhiskerRight (mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).symm _ ≪≫
      associator _ _ _)

/-- The precomposition comparison intertwines the native derived unit and the unit
of the exact precomposition. -/
@[reassoc (attr := simp)]
lemma mapDerivedCategoryPlusCompRightDerivedFunctorPlusIso_hom_fac
    [EnoughInjectives C]
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D]
    [(F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G) (HomotopyCategory.Plus.quasiIso C)] :
    (F ⋙ G).rightDerivedFunctorPlusUnith ≫
        whiskerLeft DerivedCategory.Plus.Qh
          (F.mapDerivedCategoryPlusCompRightDerivedFunctorPlusIso G).hom =
      (isoWhiskerRight (mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).symm _ ≪≫
        associator _ _ _).hom ≫ F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G :=
  Functor.rightDerivedNatTrans_fac _ _ _ _ (HomotopyCategory.Plus.quasiIso C) _

/-- The component formula for the unit compatibility of the precomposition comparison. -/
@[reassoc (attr := simp)]
lemma mapDerivedCategoryPlusCompRightDerivedFunctorPlusIso_hom_fac_app
    [EnoughInjectives C]
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D]
    [(F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G) (HomotopyCategory.Plus.quasiIso C)]
    (K : HomotopyCategory.Plus C) :
    (F ⋙ G).rightDerivedFunctorPlusUnith.app K ≫
        (F.mapDerivedCategoryPlusCompRightDerivedFunctorPlusIso G).hom.app
          (DerivedCategory.Plus.Qh.obj K) =
      DerivedCategory.Plus.Qh.map ((mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).inv.app K) ≫
        (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G).app K := by
  simpa only [NatTrans.comp_app, whiskerLeft_app, Iso.trans_hom, Iso.symm_hom,
    isoWhiskerRight_hom, whiskerRight_app, associator_hom_app, Category.comp_id] using
    congr($(F.mapDerivedCategoryPlusCompRightDerivedFunctorPlusIso_hom_fac G).app K)

/-- An isomorphism between two composites, where one side ends with an exact functor and
the other begins with an exact functor whose composition unit exhibits a right derived functor,
yields a comparison of the corresponding composites of bounded below right derived functors. -/
def rightDerivedFunctorPlusCompIso
    {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A]
    (P : A ⥤ E) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (H : E ⥤ D) [H.Additive] [EnoughInjectives E]
    [(P.mapDerivedCategoryPlus ⋙ H.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (P.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith H) (HomotopyCategory.Plus.quasiIso A)]
    (e : G ⋙ F ≅ P ⋙ H) :
    G.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus ≅
      P.mapDerivedCategoryPlus ⋙ H.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatIso _ _
    (F.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith G)
    (P.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith H) (HomotopyCategory.Plus.quasiIso A)
    ((associator _ _ _).symm ≪≫ isoWhiskerRight
      (mapHomotopyCategoryPlusCompIso e ≪≫
        (mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ H))).symm) _ ≪≫ associator _ _ _)

/-- The exact-square comparison intertwines the two units of the right derived functors. -/
@[reassoc (attr := simp)]
lemma rightDerivedFunctorPlusCompIso_hom_fac
    {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A]
    (P : A ⥤ E) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (H : E ⥤ D) [H.Additive] [EnoughInjectives E]
    [(P.mapDerivedCategoryPlus ⋙ H.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (P.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith H) (HomotopyCategory.Plus.quasiIso A)]
    (e : G ⋙ F ≅ P ⋙ H) :
    F.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith G ≫
        whiskerLeft DerivedCategory.Plus.Qh (F.rightDerivedFunctorPlusCompIso G P H e).hom =
      ((associator _ _ _).symm ≪≫ isoWhiskerRight
        (mapHomotopyCategoryPlusCompIso e ≪≫
          (mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ H))).symm) _ ≪≫
        associator _ _ _).hom ≫ P.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith H :=
  Functor.rightDerivedNatTrans_fac _ _ _ _ (HomotopyCategory.Plus.quasiIso A) _

end Composition

end CategoryTheory.Functor
