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
  {L : C ⥤ D} {R : D ⥤ C} [L.Additive] (a : L ⊣ R)

variable [PreservesFiniteLimits L] [PreservesFiniteColimits L] [TauCeti.HasKInjectiveResolutions D]

/-- An exact left adjoint on abelian categories induces a left adjoint on derived categories
to the total right derived functor of its right adjoint. -/
noncomputable def mapDerivedCategoryAdjunction :
    letI := a.right_adjoint_additive
    L.mapDerivedCategory ⊣ R.rightDerivedFunctor := by
  letI := a.right_adjoint_additive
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

end CategoryTheory.Adjunction
