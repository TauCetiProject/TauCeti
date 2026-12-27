/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Acyclic
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-!
# Exact composition of bounded below right derived functors

Exact postcomposition commutes with taking the bounded below right derived functor. Exact
precomposition also commutes with it when the composition unit exhibits a right derived
functor, in particular when the exact functor preserves injective objects, or when the second
functor is left exact and the exact functor sends injective objects to right acyclic objects
for it
(`isRightDerivedFunctor_mapDerivedCategoryPlusRightDerivedFunctorPlusUnith_of_isRightAcyclic`,
in the namespace `CategoryTheory.Functor`). An isomorphism
between two such composites induces an isomorphism between the two
composites of derived functors
(`CategoryTheory.Functor.rightDerivedFunctorPlusCompMapDerivedCategoryPlusIsoOfIso`).
Its hom is the native Mathlib composition comparison, whose factorization lemmas
provide compatibility with the homotopy-category units. In particular,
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
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (G.mapHomotopyCategoryPlus ⋙ F.mapHomotopyCategoryPlus) ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ (G.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus) :=
  TwoSquare.hComp G.rightDerivedFunctorPlusUnith F.mapDerivedCategoryPlusFactorsh.inv

/-- The postcomposition unit applies the exact derived functor to the original unit,
after identifying the two localized homotopy-category functors. This equation is not a simp
lemma: preserving the unit component lets the native composition-factorization rules match. -/
lemma rightDerivedFunctorPlusMapDerivedCategoryPlusUnith_app
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : HomotopyCategory.Plus A) :
    (G.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith F).app K =
      F.mapDerivedCategoryPlusFactorsh.inv.app (G.mapHomotopyCategoryPlus.obj K) ≫
        F.mapDerivedCategoryPlus.map (G.rightDerivedFunctorPlusUnith.app K) := by
  exact TwoSquare.hComp_app _ _ _

/-- Exact postcomposition of a bounded below right derived functor is right derived. -/
instance (G : A ⥤ C) [G.Additive] [EnoughInjectives A] :
    (G.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus).IsRightDerivedFunctor
      (G.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith F)
      (HomotopyCategory.Plus.quasiIso A) :=
  (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso _
    (fun K ↦ by
      rw [rightDerivedFunctorPlusMapDerivedCategoryPlusUnith_app]
      infer_instance)

/-- The comparison unit for exact precomposition of a bounded below right derived functor. -/
def mapDerivedCategoryPlusRightDerivedFunctorPlusUnith
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D] :
    (F.mapHomotopyCategoryPlus ⋙ G.mapHomotopyCategoryPlus) ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ (F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus) :=
  TwoSquare.hComp F.mapDerivedCategoryPlusFactorsh.inv G.rightDerivedFunctorPlusUnith

/-- The precomposition unit is the unit evaluated on the image of the homotopy-category
object, followed by the derived functor applied to the exact comparison. -/
@[simp]
lemma mapDerivedCategoryPlusRightDerivedFunctorPlusUnith_app
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D] (K : HomotopyCategory.Plus C) :
    (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G).app K =
      G.rightDerivedFunctorPlusUnith.app (F.mapHomotopyCategoryPlus.obj K) ≫
        G.rightDerivedFunctorPlus.map (F.mapDerivedCategoryPlusFactorsh.inv.app K) := by
  exact TwoSquare.hComp_app _ _ _

/-- Exact precomposition is right derived when the unit of the second functor is an isomorphism
on the images of bounded-below complexes of injective objects. -/
private theorem isRightDerivedFunctor_mapDerivedCategoryPlus_comp_of_unit_isIso
    [EnoughInjectives C]
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D]
    (h : ∀ K : HomotopyCategory.Plus (InjectiveObject C),
      IsIso (G.rightDerivedFunctorPlusUnith.app
        (F.mapHomotopyCategoryPlus.obj
          ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K)))) :
    (F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G)
      (HomotopyCategory.Plus.quasiIso C) :=
  (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso _
    (fun K ↦ by
      rw [mapDerivedCategoryPlusRightDerivedFunctorPlusUnith_app]
      have : IsIso (G.rightDerivedFunctorPlusUnith.app
          (F.mapHomotopyCategoryPlus.obj
            ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K))) := h K
      infer_instance)

/-- Precomposition by an exact injective-preserving functor computes the corresponding
right derived functor. -/
instance [EnoughInjectives C] [F.PreservesInjectiveObjects]
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D] :
    (F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G)
      (HomotopyCategory.Plus.quasiIso C) :=
  F.isRightDerivedFunctor_mapDerivedCategoryPlus_comp_of_unit_isIso
    G fun K ↦ by
      let X := F.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K)
      -- Unfolding mapHomotopyCategoryPlus and the homotopy-category quotient identifies
      -- the terms of X with F applied to the corresponding injective objects of K.
      have : ∀ n : ℤ, Injective (X.obj.as.X n) := fun n ↦
        F.injective_obj_of_injective (K.obj.as.X n).property
      infer_instance

/-- Precomposition by an exact functor computes the corresponding right derived functor when it
sends injective objects to objects that are right acyclic for the left exact second functor. -/
theorem isRightDerivedFunctor_mapDerivedCategoryPlusRightDerivedFunctorPlusUnith_of_isRightAcyclic
    [EnoughInjectives C] (G : D ⥤ B) [G.Additive] [EnoughInjectives D] [PreservesFiniteLimits G]
    (hF : ∀ I : C, Injective I → G.IsRightAcyclic (F.obj I)) :
    (F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G)
      (HomotopyCategory.Plus.quasiIso C) :=
  F.isRightDerivedFunctor_mapDerivedCategoryPlus_comp_of_unit_isIso G fun K ↦ by
    have : IsIso (G.rightDerivedFunctorPlusUnith.app
        (F.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K))) :=
      G.isIso_rightDerivedFunctorPlusUnith_app_of_isRightAcyclic
        (F.mapHomotopyCategoryPlus.obj ((InjectiveObject.ι C).mapHomotopyCategoryPlus.obj K))
        (fun n ↦ hF _ (K.obj.as.X n).property)
    infer_instance

/-- Exact postcomposition commutes with the bounded below right derived functor. -/
def rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (G ⋙ F).rightDerivedFunctorPlus ≅ G.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus :=
  Functor.rightDerivedNatIso _ _ (G ⋙ F).rightDerivedFunctorPlusUnith
    (G.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith F) (HomotopyCategory.Plus.quasiIso A)
    (isoWhiskerRight (mapHomotopyCategoryPlusCompIso (Iso.refl (G ⋙ F))).symm _)

/-- The comparison is Mathlib's canonical composition comparison. -/
@[simp]
lemma rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso_hom
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    (rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso G F).hom =
      natTransOfIsRightDerivedFunctorComp (mapHomotopyCategoryPlusCompIso (Iso.refl (G ⋙ F)))
        DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh
        (HomotopyCategory.Plus.quasiIso A) G.rightDerivedFunctorPlusUnith
        F.mapDerivedCategoryPlusFactorsh.inv (G ⋙ F).rightDerivedFunctorPlusUnith := by
  apply rightDerived_ext _ (G ⋙ F).rightDerivedFunctorPlusUnith (HomotopyCategory.Plus.quasiIso A)
  rw [comp_whiskerLeft_natTransOfIsRightDerivedFunctorComp]
  simp only [rightDerivedFunctorPlusCompMapDerivedCategoryPlusIso, rightDerivedNatIso_hom,
    rightDerivedNatTrans_fac,
    rightDerivedFunctorPlusMapDerivedCategoryPlusUnith, TwoSquare.hComp, Iso.symm_hom,
    isoWhiskerRight_hom]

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
    (isoWhiskerRight (mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).symm _)

/-- The comparison is Mathlib's canonical composition comparison. -/
@[simp]
lemma mapDerivedCategoryPlusCompRightDerivedFunctorPlusIso_hom
    [EnoughInjectives C]
    (G : D ⥤ B) [G.Additive] [EnoughInjectives D]
    [(F.mapDerivedCategoryPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (F.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith G) (HomotopyCategory.Plus.quasiIso C)] :
    (mapDerivedCategoryPlusCompRightDerivedFunctorPlusIso F G).hom =
      natTransOfIsRightDerivedFunctorComp (mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G)))
        DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh
        (HomotopyCategory.Plus.quasiIso C) F.mapDerivedCategoryPlusFactorsh.inv
        G.rightDerivedFunctorPlusUnith (F ⋙ G).rightDerivedFunctorPlusUnith := by
  apply rightDerived_ext _ (F ⋙ G).rightDerivedFunctorPlusUnith (HomotopyCategory.Plus.quasiIso C)
  rw [comp_whiskerLeft_natTransOfIsRightDerivedFunctorComp]
  simp only [mapDerivedCategoryPlusCompRightDerivedFunctorPlusIso, rightDerivedNatIso_hom,
    rightDerivedNatTrans_fac,
    mapDerivedCategoryPlusRightDerivedFunctorPlusUnith, TwoSquare.hComp, Iso.symm_hom,
    isoWhiskerRight_hom]

/-- An isomorphism between two composites, where one side ends with an exact functor and
the other begins with an exact functor whose composition unit exhibits a right derived functor,
yields a comparison of the corresponding composites of bounded below right derived functors. -/
def rightDerivedFunctorPlusCompMapDerivedCategoryPlusIsoOfIso
    {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (P : A ⥤ E) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (H : E ⥤ D) [H.Additive] [EnoughInjectives E]
    [(P.mapDerivedCategoryPlus ⋙ H.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (P.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith H) (HomotopyCategory.Plus.quasiIso A)]
    (e : G ⋙ F ≅ P ⋙ H) :
    G.rightDerivedFunctorPlus ⋙ F.mapDerivedCategoryPlus ≅
      P.mapDerivedCategoryPlus ⋙ H.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatIso _ _
    (G.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith F)
    (P.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith H) (HomotopyCategory.Plus.quasiIso A)
    (isoWhiskerRight
      (mapHomotopyCategoryPlusCompIso e ≪≫
        (mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ H))).symm) _)

/-- The comparison is Mathlib's canonical composition comparison. -/
@[simp]
lemma rightDerivedFunctorPlusCompMapDerivedCategoryPlusIsoOfIso_hom
    {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
    (G : A ⥤ C) [G.Additive] [EnoughInjectives A]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (P : A ⥤ E) [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (H : E ⥤ D) [H.Additive] [EnoughInjectives E]
    [(P.mapDerivedCategoryPlus ⋙ H.rightDerivedFunctorPlus).IsRightDerivedFunctor
      (P.mapDerivedCategoryPlusRightDerivedFunctorPlusUnith H) (HomotopyCategory.Plus.quasiIso A)]
    (e : G ⋙ F ≅ P ⋙ H) :
    (rightDerivedFunctorPlusCompMapDerivedCategoryPlusIsoOfIso G F P H e).hom =
      natTransOfIsRightDerivedFunctorComp
        (mapHomotopyCategoryPlusCompIso e ≪≫
          (mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ H))).symm).symm
        DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh DerivedCategory.Plus.Qh
        (HomotopyCategory.Plus.quasiIso A) P.mapDerivedCategoryPlusFactorsh.inv
        H.rightDerivedFunctorPlusUnith
        (G.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith F) := by
  apply rightDerived_ext _ (G.rightDerivedFunctorPlusMapDerivedCategoryPlusUnith F)
    (HomotopyCategory.Plus.quasiIso A)
  rw [comp_whiskerLeft_natTransOfIsRightDerivedFunctorComp]
  simp only [rightDerivedFunctorPlusCompMapDerivedCategoryPlusIsoOfIso, rightDerivedNatIso_hom,
    rightDerivedNatTrans_fac,
    mapDerivedCategoryPlusRightDerivedFunctorPlusUnith, TwoSquare.hComp,
    Iso.symm_inv, isoWhiskerRight_hom]

end Composition

end CategoryTheory.Functor
