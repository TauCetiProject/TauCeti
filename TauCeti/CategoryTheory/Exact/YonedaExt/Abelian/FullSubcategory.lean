/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.YonedaExt.FullSubcategory
public import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.Derived
public import TauCeti.CategoryTheory.Exact.YonedaExt.TrivialIdeal

/-!
# Derived extensions in an extension-closed full subcategory

For a full additive subcategory closed under extensions in an abelian category,
internal Yoneda extensions identify with ambient derived Ext in degree one.
This detects projective and injective objects for the induced exact structure
without assuming enough of either.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Abelian

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {P : ObjectProperty C} [P.ContainsZero] [P.IsClosedUnderBinaryProducts]
  (hP : (ExactStructure.abelian C).IsExtensionClosed P)

/-- The internal Yoneda group identifies additively with ambient derived Ext. -/
noncomputable def Ext1.fullSubcategoryAddEquiv (Z X : P.FullSubcategory) :
    ((ExactStructure.abelian C).fullSubcategory P hP).Ext1 Z X ≃+
      Ext.{w} Z.obj X.obj 1 :=
  -- Use the integer action induced by the linear category, as in the derived comparison.
  letI : Module ℤ (Ext.{w} Z.obj X.obj 1) := Ext.instModule
  (Ext1.fullSubcategoryEquiv hP Z X).trans (Ext1.abelianLinearEquiv ℤ Z.obj X.obj).toAddEquiv

/-- The comparison to derived Ext takes the derived class of the ambient extension. -/
@[simp]
theorem Ext1.fullSubcategoryAddEquiv_apply {Z X : P.FullSubcategory}
    (ξ : ((ExactStructure.abelian C).fullSubcategory P hP).Ext1 Z X) :
    Ext1.fullSubcategoryAddEquiv hP Z X ξ = (Ext1.ambient hP ξ).toExt := by
  rw [← Ext1.fullSubcategoryEquiv_apply]
  exact Ext1.abelianLinearEquiv_apply ℤ (Ext1.fullSubcategoryEquiv hP Z X ξ)

/-- The inverse comparison recovers an internal class from its ambient derived class. -/
@[simp]
theorem Ext1.fullSubcategoryAddEquiv_symm_toExt_ambient {Z X : P.FullSubcategory}
    (ξ : ((ExactStructure.abelian C).fullSubcategory P hP).Ext1 Z X) :
    (Ext1.fullSubcategoryAddEquiv hP Z X).symm (Ext1.ambient hP ξ).toExt = ξ := by
  simpa only [Ext1.fullSubcategoryAddEquiv_apply] using
    (Ext1.fullSubcategoryAddEquiv hP Z X).symm_apply_apply ξ

/-- The internal representative of a derived class gives back the original class. -/
@[simp]
theorem Ext1.toExt_ambient_fullSubcategoryAddEquiv_symm {Z X : P.FullSubcategory}
    (α : Ext.{w} Z.obj X.obj 1) :
    (Ext1.ambient hP ((Ext1.fullSubcategoryAddEquiv hP Z X).symm α)).toExt = α := by
  simpa only [Ext1.fullSubcategoryAddEquiv_apply] using
    (Ext1.fullSubcategoryAddEquiv hP Z X).apply_symm_apply α

/-- Vanishing of internal Yoneda classes can be tested in ambient degree-one Ext. -/
theorem forall_ext1_eq_zero_fullSubcategory_iff (Z X : P.FullSubcategory) :
    (∀ ξ : ((ExactStructure.abelian C).fullSubcategory P hP).Ext1 Z X, ξ = 0) ↔
      Subsingleton (Ext.{w} Z.obj X.obj 1) := by
  let e : ((ExactStructure.abelian C).fullSubcategory P hP).Ext1 Z X ≃+
      Ext.{w} Z.obj X.obj 1 := Ext1.fullSubcategoryAddEquiv hP Z X
  exact (subsingleton_iff_forall_eq 0).symm.trans e.toEquiv.subsingleton_congr

/-- Projectivity for the induced exact structure is detected by ambient extensions
with kernel in the subcategory. -/
theorem isProjective_fullSubcategory_iff (X : P.FullSubcategory) :
    ((ExactStructure.abelian C).fullSubcategory P hP).isProjective X ↔
      ∀ Y : P.FullSubcategory, Subsingleton (Ext.{w} X.obj Y.obj 1) := by
  rw [isProjective_iff_forall_ext1_eq_zero]
  exact forall_congr' fun Y ↦ forall_ext1_eq_zero_fullSubcategory_iff hP X Y

/-- Injectivity for the induced exact structure is detected by ambient extensions
with cokernel in the subcategory. -/
theorem isInjective_fullSubcategory_iff (X : P.FullSubcategory) :
    ((ExactStructure.abelian C).fullSubcategory P hP).isInjective X ↔
      ∀ Y : P.FullSubcategory, Subsingleton (Ext.{w} Y.obj X.obj 1) := by
  rw [isInjective_iff_forall_ext1_eq_zero]
  exact forall_congr' fun Y ↦ forall_ext1_eq_zero_fullSubcategory_iff hP Y X

end TauCeti.ExactStructure
