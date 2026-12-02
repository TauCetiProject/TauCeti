/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Derived adjunction for an exact left adjoint

The derived-category functor of an exact left adjoint is left adjoint to the total right
derived functor of its right adjoint (`Adjunction.mapDerivedCategoryAdjunction`). It is
obtained from the adjunction on homotopy categories `Adjunction.mapHomotopyCategory` by
Mathlib's `CategoryTheory.Adjunction.derived`; its unit and counit are characterized on objects
of the homotopy category.
-/

public section

open CategoryTheory Functor Limits DerivedCategory HomologicalComplex

universe w w' v v' u u'

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)

variable [PreservesFiniteLimits L] [TauCeti.HasKInjectiveResolutions D]

/-- An exact left adjoint on abelian categories induces a left adjoint on derived categories
to the total right derived functor of its right adjoint. -/
noncomputable def mapDerivedCategoryAdjunction :
    letI := a.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    L.mapDerivedCategory ⊣ R.rightDerivedFunctor := by
  have := a.isLeftAdjoint
  have := L.additive_of_preserves_binary_products
  have := a.right_adjoint_additive
  let α := L.mapDerivedCategoryFactorsh.hom
  have : L.mapDerivedCategory.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ L.mapDerivedCategoryFactorsh
  have : (L.mapDerivedCategory ⋙ R.rightDerivedFunctor).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ whiskerRight α R.rightDerivedFunctor)
      (HomotopyCategory.quasiIso C (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight
        L.mapDerivedCategoryFactorsh R.rightDerivedFunctor)
  exact (a.mapHomotopyCategory (.up ℤ)).derived (HomotopyCategory.quasiIso C (.up ℤ))
    (HomotopyCategory.quasiIso D (.up ℤ)) α R.rightDerivedFunctorUnith

/-- The unit of the derived adjunction is induced by the unit of the adjunction on homotopy
categories. -/
@[reassoc (attr := simp)]
lemma mapDerivedCategoryAdjunction_unit_fac_app (K : HomotopyCategory C (.up ℤ)) :
    letI := a.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    a.mapDerivedCategoryAdjunction.unit.app (Qh.obj K) ≫
        R.rightDerivedFunctor.map (L.mapDerivedCategoryFactorsh.hom.app K) =
      Qh.map ((a.mapHomotopyCategory (.up ℤ)).unit.app K) ≫
        R.rightDerivedFunctorUnith.app ((L.mapHomotopyCategory (.up ℤ)).obj K) := by
  simp [mapDerivedCategoryAdjunction]

/-- The counit of the derived adjunction is induced by the counit of the adjunction on
homotopy categories. -/
@[reassoc (attr := simp)]
lemma mapDerivedCategoryAdjunction_counit_fac_app (K : HomotopyCategory D (.up ℤ)) :
    letI := a.isLeftAdjoint
    letI := L.additive_of_preserves_binary_products
    letI := a.right_adjoint_additive
    L.mapDerivedCategory.map (R.rightDerivedFunctorUnith.app K) ≫
        a.mapDerivedCategoryAdjunction.counit.app (Qh.obj K) =
      L.mapDerivedCategoryFactorsh.hom.app ((R.mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((a.mapHomotopyCategory (.up ℤ)).counit.app K) := by
  simp [mapDerivedCategoryAdjunction]

end CategoryTheory.Adjunction
