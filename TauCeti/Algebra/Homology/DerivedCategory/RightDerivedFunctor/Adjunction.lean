/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Adjunction
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Derived adjunction for an exact left adjoint

An adjunction of additive functors descends to homotopy categories. If the left adjoint is exact,
it inverts quasi-isomorphisms after passing to the derived category. Its induced derived-category
functor is therefore left adjoint to the total right derived functor of its right adjoint, by
Mathlib's `CategoryTheory.Adjunction.derived`.
-/

public section

open CategoryTheory Functor Limits DerivedCategory HomologicalComplex

universe w w' v v' u u'

namespace CategoryTheory.Adjunction

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] [R.Additive] (a : L ⊣ R)

private noncomputable def homotopyAdj :
    L.mapHomotopyCategory (.up ℤ) ⊣ R.mapHomotopyCategory (.up ℤ) := by
  letI : CatCommSq (L.mapHomologicalComplex (.up ℤ)) (HomotopyCategory.quotient _ _)
      (HomotopyCategory.quotient _ _) (L.mapHomotopyCategory (.up ℤ)) :=
    ⟨(L.mapHomotopyCategoryFactors _).symm⟩
  letI : CatCommSq (R.mapHomologicalComplex (.up ℤ)) (HomotopyCategory.quotient _ _)
      (HomotopyCategory.quotient _ _) (R.mapHomotopyCategory (.up ℤ)) :=
    ⟨(R.mapHomotopyCategoryFactors _).symm⟩
  exact
  (a.mapHomologicalComplex (.up ℤ)).localization (HomotopyCategory.quotient _ _)
    (homotopyEquivalences _ _) (HomotopyCategory.quotient _ _) (homotopyEquivalences _ _) _ _

variable [PreservesFiniteLimits L] [PreservesFiniteColimits L] [TauCeti.HasKInjectiveResolutions D]

/-- An exact left adjoint on abelian categories induces a left adjoint on derived categories
to the total right derived functor of its right adjoint. -/
noncomputable def mapDerivedCategoryAdjunction : L.mapDerivedCategory ⊣ R.rightDerivedFunctor := by
  let α := L.mapDerivedCategoryFactorsh.hom
  have : L.mapDerivedCategory.IsLeftDerivedFunctor α (HomotopyCategory.quasiIso C (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ L.mapDerivedCategoryFactorsh
  have : (L.mapDerivedCategory ⋙ R.rightDerivedFunctor).IsLeftDerivedFunctor
      ((Functor.associator _ _ _).inv ≫ whiskerRight α R.rightDerivedFunctor)
      (HomotopyCategory.quasiIso C (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _
      ((Functor.associator _ _ _).symm ≪≫ isoWhiskerRight
        L.mapDerivedCategoryFactorsh R.rightDerivedFunctor)
  exact (a.homotopyAdj).derived (HomotopyCategory.quasiIso C (.up ℤ))
    (HomotopyCategory.quasiIso D (.up ℤ)) α R.rightDerivedFunctorUnith

end CategoryTheory.Adjunction
