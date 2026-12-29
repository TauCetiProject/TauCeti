/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
import TauCeti.Algebra.Homology.HomotopyCategory.Functor

/-!
# Shifts and comparisons of right derived functors

The following comparisons of right derived functors commute with shifts:

* `CategoryTheory.Functor.rightDerivedFunctorIsoMapDerivedCategory_commShift`: the comparison from
  the right derived functor of an exact functor to its termwise derived action;
* `CategoryTheory.Functor.rightDerivedFunctorIdIso_hom_commShift`: the identification
  `CategoryTheory.Functor.rightDerivedFunctorIdIso` of the right derived functor of the identity
  with the identity;
* `CategoryTheory.NatIso.rightDerivedFunctor_hom_commShift`: the comparison
  `CategoryTheory.NatIso.rightDerivedFunctor e` induced by an isomorphism `e` of additive functors.

This permits transporting derived adjunctions across these comparisons while keeping the shift
structures.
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

variable (C) in
/-- The identification of the right derived functor of the identity with the identity commutes
with shifts. -/
instance rightDerivedFunctorIdIso_hom_commShift :
    NatTrans.CommShift (rightDerivedFunctorIdIso C).hom ℤ := by
  rw [rightDerivedFunctorIdIso_hom]
  infer_instance

end CategoryTheory.Functor

namespace CategoryTheory.NatIso

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [HasKInjectiveResolutions C]
  {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- The comparison of right derived functors induced by an isomorphism of additive functors
commutes with shifts. -/
instance rightDerivedFunctor_hom_commShift (e : F ≅ G) :
    NatTrans.CommShift (rightDerivedFunctor e).hom ℤ :=
  have : NatTrans.CommShift (NatIso.mapHomotopyCategory e (.up ℤ)).hom ℤ := by
    rw [mapHomotopyCategory_hom]
    infer_instance
  NatTrans.CommShift.of_isRightDerivedFunctor F.rightDerivedFunctorUnith
    G.rightDerivedFunctorUnith (Functor.whiskerRight (mapHomotopyCategory e (.up ℤ)).hom Qh)
    (HomotopyCategory.quasiIso C (.up ℤ)) (by ext K; simp [comp_rightDerivedFunctor_hom_app])

end CategoryTheory.NatIso
