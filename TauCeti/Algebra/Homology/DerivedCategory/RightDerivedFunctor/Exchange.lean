/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.Square
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Derived exchange on objects concentrated in one degree

The mate of a square of exact functors on derived categories agrees with the ordinary mate
on objects concentrated in one degree, after inserting the comparisons from the single
complex of the right adjoint to the total right derived functor. This uses Mathlib's
`CategoryTheory.mateEquiv_counit` and the counit comparison for the derived adjunction
`CategoryTheory.Adjunction.mapDerivedCategoryAdjunction`.

For an object placed in degree zero, taking degree-zero cohomology identifies the resulting
map with the ordinary mate between the underived functors.
-/

public noncomputable section

open CategoryTheory DerivedCategory Limits Functor

universe w₁ w₂ w₃ w₄

namespace CategoryTheory.Functor

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B] [HasDerivedCategory.{w₃} C]

/-- After an exact functor, the degree-zero cohomology of a total right derived functor on
a single object identifies with the composite of the ordinary functors. -/
def rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso
    (R : A ⥤ B) (G : B ⥤ C) [R.Additive] [PreservesFiniteLimits R]
    [HasInjectiveResolutions A] [TauCeti.HasKInjectiveResolutions A]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (X : A) :
    G.obj (R.obj X) ≅
      (homologyFunctor C 0).obj
        (G.mapDerivedCategory.obj (R.rightDerivedFunctor.obj ((singleFunctor A 0).obj X))) := by
  let u := (R.rightDerivedFunctorSingleUnit 0).app X
  let h := G.mapDerivedCategoryCompHomologyFunctorIso 0
  have : IsIso ((homologyFunctor C 0).map (G.mapDerivedCategory.map u)) := by
    rw [← isIso_comp_right_iff _ (h.hom.app (R.rightDerivedFunctor.obj
      ((singleFunctor A 0).obj X))), dsimp% h.hom.naturality u]
    dsimp only [u]
    infer_instance
  exact ((singleFunctorCompHomologyFunctorIso C 0).app (G.obj (R.obj X))).symm ≪≫
    (homologyFunctor C 0).mapIso ((G.mapDerivedCategorySingleFunctor 0).app (R.obj X)).symm ≪≫
    asIso ((homologyFunctor C 0).map (G.mapDerivedCategory.map u))

/-- The degree-zero comparison for an exact functor after a total right derived functor
uses the exact functor's single-complex comparison followed by the right derived unit. -/
@[simp, reassoc]
theorem rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso_hom
    (R : A ⥤ B) (G : B ⥤ C) [R.Additive] [PreservesFiniteLimits R]
    [HasInjectiveResolutions A] [TauCeti.HasKInjectiveResolutions A]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G] (X : A) :
    (R.rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso G X).hom =
      (singleFunctorCompHomologyFunctorIso C 0).inv.app (G.obj (R.obj X)) ≫
        (homologyFunctor C 0).map ((G.mapDerivedCategorySingleFunctor 0).inv.app (R.obj X)) ≫
        (homologyFunctor C 0).map (G.mapDerivedCategory.map
          ((R.rightDerivedFunctorSingleUnit 0).app X)) := by
  simp [rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso]

/-- Before a total right derived functor, the image of a single object under an exact functor
can be replaced by the single complex of its ordinary image, and degree-zero cohomology
then recovers the ordinary composite. -/
def mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso
    (H : A ⥤ B) (R : B ⥤ C) [R.Additive] [PreservesFiniteLimits R]
    [HasInjectiveResolutions B] [TauCeti.HasKInjectiveResolutions B]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (X : A) :
    R.obj (H.obj X) ≅
      (homologyFunctor C 0).obj
        (R.rightDerivedFunctor.obj (H.mapDerivedCategory.obj ((singleFunctor A 0).obj X))) :=
  ((singleFunctorCompHomologyFunctorIso C 0).app (R.obj (H.obj X))).symm ≪≫
    asIso ((homologyFunctor C 0).map ((R.rightDerivedFunctorSingleUnit 0).app (H.obj X))) ≪≫
    (R.rightDerivedFunctor ⋙ homologyFunctor C 0).mapIso
      ((H.mapDerivedCategorySingleFunctor 0).app X).symm

/-- The degree-zero comparison for a total right derived functor after an exact functor
uses the right derived unit followed by the exact functor's single-complex comparison. -/
@[simp, reassoc]
theorem mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso_hom
    (H : A ⥤ B) (R : B ⥤ C) [R.Additive] [PreservesFiniteLimits R]
    [HasInjectiveResolutions B] [TauCeti.HasKInjectiveResolutions B]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] (X : A) :
    (H.mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso R X).hom =
      (singleFunctorCompHomologyFunctorIso C 0).inv.app (R.obj (H.obj X)) ≫
        (homologyFunctor C 0).map ((R.rightDerivedFunctorSingleUnit 0).app (H.obj X)) ≫
        (homologyFunctor C 0).map (R.rightDerivedFunctor.map
          ((H.mapDerivedCategorySingleFunctor 0).inv.app X)) := by
  simp [mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso]

end CategoryTheory.Functor

namespace CategoryTheory.TwoSquare

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  [HasDerivedCategory.{w₃} C] [HasDerivedCategory.{w₄} D]
  [TauCeti.HasKInjectiveResolutions C] [TauCeti.HasKInjectiveResolutions D]
  {G : A ⥤ B} {H : C ⥤ D} {L : A ⥤ C} {L' : B ⥤ D} {R : C ⥤ A} {R' : D ⥤ B}
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [L'.Additive] [PreservesFiniteLimits L'] [PreservesFiniteColimits L']
  [R.Additive] [R'.Additive]

/-- On an object concentrated in one degree, the comparison to total right derived functors
intertwines the mate of the ordinary square and the mate of the derived square. -/
@[reassoc]
theorem mateEquiv_mapDerivedCategory_app_singleFunctor_obj
    (α : TwoSquare G L L' H) (a : L ⊣ R) (a' : L' ⊣ R') (X : C) (n : ℤ) :
    (G.mapDerivedCategorySingleFunctor n).inv.app (R.obj X) ≫
        G.mapDerivedCategory.map ((R.rightDerivedFunctorSingleUnit n).app X) ≫
        (mateEquiv a.mapDerivedCategoryAdjunction a'.mapDerivedCategoryAdjunction
          α.mapDerivedCategory).app ((singleFunctor C n).obj X) =
      (singleFunctor B n).map ((mateEquiv a a' α).app X) ≫
        (R'.rightDerivedFunctorSingleUnit n).app (H.obj X) ≫
        R'.rightDerivedFunctor.map ((H.mapDerivedCategorySingleFunctor n).inv.app X) := by
  apply (a'.mapDerivedCategoryAdjunction.homEquiv _ _).symm.injective
  rw [← cancel_mono ((H.mapDerivedCategorySingleFunctor n).hom.app X)]
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    Functor.comp_obj]
  -- Move the source comparison through the square and compute the upper counit.
  rw [reassoc_of% (mateEquiv_counit a.mapDerivedCategoryAdjunction
    a'.mapDerivedCategoryAdjunction α.mapDerivedCategory ((singleFunctor C n).obj X)),
    dsimp% α.mapDerivedCategory.naturality_assoc ((R.rightDerivedFunctorSingleUnit n).app X),
    ← H.mapDerivedCategory.map_comp_assoc,
    a.mapDerivedCategory_map_rightDerivedFunctorSingleUnit_app_comp_counit_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [dsimp% (H.mapDerivedCategorySingleFunctor n).hom.naturality (a.counit.app X),
    α.mapDerivedCategory_app_singleFunctor_obj_assoc]
  rw [← L'.mapDerivedCategory.map_comp_assoc ((G.mapDerivedCategorySingleFunctor n).inv.app _),
    Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
  -- Move the target comparison across the lower counit.
  rw [dsimp% a'.mapDerivedCategoryAdjunction.counit.naturality_assoc
    ((H.mapDerivedCategorySingleFunctor n).inv.app X),
    Iso.inv_hom_id_app]
  simp only [Functor.comp_obj, Category.comp_id]
  rw [a'.mapDerivedCategory_map_rightDerivedFunctorSingleUnit_app_comp_counit_app]
  rw [dsimp% (L'.mapDerivedCategorySingleFunctor n).hom.naturality_assoc]
  simp only [← (singleFunctor D n).map_comp, mateEquiv_counit]

variable [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  [PreservesFiniteLimits R] [PreservesFiniteLimits R']

/-- The degree-zero cohomology of the derived mate on an object placed in degree zero is
the ordinary mate under the canonical comparisons of the source and target. -/
@[reassoc]
theorem homologyFunctor_map_mateEquiv_mapDerivedCategory_app_singleFunctor_obj
    (α : TwoSquare G L L' H) (a : L ⊣ R) (a' : L' ⊣ R') (X : C) :
    (R.rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso G X).hom ≫
        (homologyFunctor B 0).map
          ((mateEquiv a.mapDerivedCategoryAdjunction a'.mapDerivedCategoryAdjunction
            α.mapDerivedCategory).app ((singleFunctor C 0).obj X)) =
      (mateEquiv a a' α).app X ≫
        (H.mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso R' X).hom := by
  have h := congrArg ((homologyFunctor B 0).map)
    (α.mateEquiv_mapDerivedCategory_app_singleFunctor_obj a a' X 0)
  simp only [Functor.map_comp] at h
  simp only [rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso_hom,
    mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso_hom, Category.assoc]
  rw [h, ← dsimp% (singleFunctorCompHomologyFunctorIso B 0).inv.naturality_assoc]
  simp only [Functor.comp_obj]

end CategoryTheory.TwoSquare
