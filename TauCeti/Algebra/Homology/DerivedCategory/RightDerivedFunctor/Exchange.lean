/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
public import TauCeti.Algebra.Homology.DerivedCategory.Square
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

namespace CategoryTheory.TwoSquare

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
  [HasDerivedCategory.{w₃} C] [HasDerivedCategory.{w₄} D]
  [TauCeti.HasKInjectiveResolutions C] [TauCeti.HasKInjectiveResolutions D]
  {G : A ⥤ B} {H : C ⥤ D} {L : A ⥤ C} {L' : B ⥤ D} {R : C ⥤ A} {R' : D ⥤ B}
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [PreservesFiniteLimits L] [PreservesFiniteLimits L']

/-- On an object concentrated in one degree, the comparison to total right derived functors
intertwines the mate of the ordinary square and the mate of the derived square. -/
@[reassoc]
theorem mateEquiv_mapDerivedCategory_app_singleFunctor_obj
    (α : TwoSquare G L L' H) (a : L ⊣ R) (a' : L' ⊣ R') (X : C) (n : ℤ) :
    letI := a.isLeftAdjoint
    letI := a'.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := L'.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    letI := a'.right_adjoint_additive
    (G.mapDerivedCategorySingleFunctor n).inv.app (R.obj X) ≫
        G.mapDerivedCategory.map ((R.rightDerivedFunctorSingleUnit n).app X) ≫
        (mateEquiv a.mapDerivedCategoryAdjunction a'.mapDerivedCategoryAdjunction
          α.mapDerivedCategory).app ((singleFunctor C n).obj X) =
      (singleFunctor B n).map ((mateEquiv a a' α).app X) ≫
        (R'.rightDerivedFunctorSingleUnit n).app (H.obj X) ≫
        R'.rightDerivedFunctor.map ((H.mapDerivedCategorySingleFunctor n).inv.app X) := by
  have := a.isLeftAdjoint
  have := a'.isLeftAdjoint
  have := L.additive_of_preserves_binary_products
  have := L'.additive_of_preserves_binary_products
  have := a.right_adjoint_additive
  have := a'.right_adjoint_additive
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

/-- The degree-zero cohomology of the derived mate on an object placed in degree zero is
the ordinary mate under the canonical comparisons of the source and target. -/
@[reassoc]
theorem homologyFunctor_map_mateEquiv_mapDerivedCategory_app_singleFunctor_obj
    (α : TwoSquare G L L' H) (a : L ⊣ R) (a' : L' ⊣ R') (X : C) :
    letI := a.isLeftAdjoint
    letI := a'.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := L'.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    letI := a'.right_adjoint_additive
    letI := a.isRightAdjoint
    letI := a'.isRightAdjoint
    (R.rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso G).hom.app X ≫
        (homologyFunctor B 0).map
          ((mateEquiv a.mapDerivedCategoryAdjunction a'.mapDerivedCategoryAdjunction
            α.mapDerivedCategory).app ((singleFunctor C 0).obj X)) =
      (mateEquiv a a' α).app X ≫
        (H.mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso R').hom.app X := by
  have := a.isLeftAdjoint
  have := a'.isLeftAdjoint
  have := L.additive_of_preserves_binary_products
  have := L'.additive_of_preserves_binary_products
  have := a.right_adjoint_additive
  have := a'.right_adjoint_additive
  have := a.isRightAdjoint
  have := a'.isRightAdjoint
  have h := congrArg ((homologyFunctor B 0).map)
    (α.mateEquiv_mapDerivedCategory_app_singleFunctor_obj a a' X 0)
  simp only [Functor.map_comp] at h
  simp only [rightDerivedFunctorCompMapDerivedCategoryHomologyZeroIso_hom_app,
    mapDerivedCategoryCompRightDerivedFunctorHomologyZeroIso_hom_app, Category.assoc]
  rw [h]
  simpa only [Functor.comp_map, Functor.comp_obj, Functor.id_map] using
    ((singleFunctorCompHomologyFunctorIso B 0).inv.naturality_assoc
      ((mateEquiv a a' α).app X) _).symm

end CategoryTheory.TwoSquare
