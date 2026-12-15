/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Basic
import TauCeti.CategoryTheory.Shift.CommShift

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
  have : IsIso F.rightDerivedFunctorUnith := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro K
    exact IsIso.of_isIso_fac_right (F.comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app K)
  have h : whiskerLeft Qh F.rightDerivedFunctorIsoMapDerivedCategory.hom =
      CategoryTheory.inv F.rightDerivedFunctorUnith ≫ F.mapDerivedCategoryFactorsh.inv := by
    apply NatTrans.ext'
    funext K
    simp only [whiskerLeft_app, NatTrans.comp_app, NatIso.isIso_inv_app, IsIso.eq_inv_comp]
    exact F.comp_rightDerivedFunctorIsoMapDerivedCategory_hom_app K
  have : NatTrans.CommShift (CategoryTheory.inv F.rightDerivedFunctorUnith) ℤ :=
    NatTrans.CommShift.of_isIso _ _
  have : NatTrans.CommShift (whiskerLeft Qh F.rightDerivedFunctorIsoMapDerivedCategory.hom) ℤ := by
    rw [h]
    infer_instance
  exact TauCeti.natTrans_commShift_of_whiskerLeft Qh

end CategoryTheory.Functor
