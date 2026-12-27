/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift

/-!
# Shifts and the right derived functor of an exact functor

The comparison from the right derived functor of an exact functor to its termwise derived
action is compatible with shifts. This permits transporting derived adjunctions across the
comparison while keeping the shift structures.
-/

public section

open CategoryTheory DerivedCategory Limits TauCeti

universe w w' v v' u u'

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasKInjectiveResolutions C]
  (F : C ⥤ D) [F.Additive]

/-- The comparison of the right derived functor of an exact functor with its termwise
derived action commutes with shifts. -/
instance rightDerivedFunctorIsoMapDerivedCategory_commShift [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] :
    NatTrans.CommShift F.rightDerivedFunctorIsoMapDerivedCategory.hom ℤ := by
  refine NatTrans.CommShift.of_isRightDerivedFunctor F.rightDerivedFunctorUnith
    F.mapDerivedCategoryFactorsh.inv (𝟙 _) (HomotopyCategory.quasiIso C (.up ℤ)) ?_
  apply NatTrans.ext'
  funext K
  simpa only [NatTrans.comp_app, whiskerLeft_app, NatTrans.id_app, Category.id_comp] using
    F.comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app K

end CategoryTheory.Functor
