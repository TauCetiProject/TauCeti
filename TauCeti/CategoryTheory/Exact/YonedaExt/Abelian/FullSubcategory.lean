/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.YonedaExt.FullSubcategory
public import TauCeti.CategoryTheory.Exact.YonedaExt.Abelian.Derived

/-!
# Derived extensions in an extension-closed full subcategory

For a full additive subcategory closed under extensions in an abelian category,
internal Yoneda extensions identify with ambient derived Ext in degree one.
The identification is linear over any ring acting linearly on the ambient category.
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

section Linear

variable (R : Type*) [Ring R] [Linear R C]

/-- Inclusion followed by the linear comparison with ambient derived Ext. -/
noncomputable def Ext1.fullSubcategoryExtLinearEquiv (Z X : P.FullSubcategory) :
    ((ExactStructure.abelian C).fullSubcategory P hP).Ext1 Z X ≃ₗ[R] Ext.{w} Z.obj X.obj 1 :=
  (Ext1.fullSubcategoryLinearEquiv hP R Z X).trans (Ext1.abelianLinearEquiv R Z.obj X.obj)

/-- The linear comparison sends an internal extension to its ambient derived class. -/
@[simp]
theorem Ext1.fullSubcategoryExtLinearEquiv_apply {Z X : P.FullSubcategory}
    (ξ : ((ExactStructure.abelian C).fullSubcategory P hP).Ext1 Z X) :
    Ext1.fullSubcategoryExtLinearEquiv hP R Z X ξ =
      (Ext1.map (isConflationExact_ι hP) ξ).toExt := by
  rw [Ext1.fullSubcategoryExtLinearEquiv, LinearEquiv.trans_apply,
    Ext1.abelianLinearEquiv_apply, Ext1.fullSubcategoryLinearEquiv_apply]

/-- Passing to the ambient derived class and back recovers the internal class. -/
@[simp]
theorem Ext1.fullSubcategoryExtLinearEquiv_symm_toExt_map {Z X : P.FullSubcategory}
    (ξ : ((ExactStructure.abelian C).fullSubcategory P hP).Ext1 Z X) :
    (Ext1.fullSubcategoryExtLinearEquiv hP R Z X).symm
      (Ext1.map (isConflationExact_ι hP) ξ).toExt = ξ := by
  simpa only [Ext1.fullSubcategoryExtLinearEquiv_apply] using
    (Ext1.fullSubcategoryExtLinearEquiv hP R Z X).symm_apply_apply ξ

/-- The internal representative maps back to the original derived class. -/
@[simp]
theorem Ext1.toExt_map_fullSubcategoryExtLinearEquiv_symm {Z X : P.FullSubcategory}
    (α : Ext.{w} Z.obj X.obj 1) :
    (Ext1.map (isConflationExact_ι hP)
      ((Ext1.fullSubcategoryExtLinearEquiv hP R Z X).symm α)).toExt = α := by
  simpa only [Ext1.fullSubcategoryExtLinearEquiv_apply] using
    (Ext1.fullSubcategoryExtLinearEquiv hP R Z X).apply_symm_apply α

end Linear

/-- The internal Yoneda group identifies additively with ambient derived Ext. -/
noncomputable def Ext1.fullSubcategoryExtAddEquiv (Z X : P.FullSubcategory) :
    ((ExactStructure.abelian C).fullSubcategory P hP).Ext1 Z X ≃+
      Ext.{w} Z.obj X.obj 1 :=
  -- Forget scalars before specializing, since Ext has two integer module structures.
  let forget (R : Type) [Ring R] [Linear R C] :=
    (Ext1.fullSubcategoryExtLinearEquiv hP R Z X).toAddEquiv
  forget ℤ

/-- The comparison to derived Ext takes the derived class of the ambient extension. -/
@[simp]
theorem Ext1.fullSubcategoryExtAddEquiv_apply {Z X : P.FullSubcategory}
    (ξ : ((ExactStructure.abelian C).fullSubcategory P hP).Ext1 Z X) :
    Ext1.fullSubcategoryExtAddEquiv hP Z X ξ =
      (Ext1.map (isConflationExact_ι hP) ξ).toExt := by
  exact Ext1.fullSubcategoryExtLinearEquiv_apply hP ℤ ξ

/-- The inverse comparison recovers an internal class from its ambient derived class. -/
@[simp]
theorem Ext1.fullSubcategoryExtAddEquiv_symm_toExt_map {Z X : P.FullSubcategory}
    (ξ : ((ExactStructure.abelian C).fullSubcategory P hP).Ext1 Z X) :
    (Ext1.fullSubcategoryExtAddEquiv hP Z X).symm
      (Ext1.map (isConflationExact_ι hP) ξ).toExt = ξ := by
  simpa only [Ext1.fullSubcategoryExtAddEquiv_apply] using
    (Ext1.fullSubcategoryExtAddEquiv hP Z X).symm_apply_apply ξ

/-- The internal representative of a derived class gives back the original class. -/
@[simp]
theorem Ext1.toExt_map_fullSubcategoryExtAddEquiv_symm {Z X : P.FullSubcategory}
    (α : Ext.{w} Z.obj X.obj 1) :
    (Ext1.map (isConflationExact_ι hP)
      ((Ext1.fullSubcategoryExtAddEquiv hP Z X).symm α)).toExt = α := by
  simpa only [Ext1.fullSubcategoryExtAddEquiv_apply] using
    (Ext1.fullSubcategoryExtAddEquiv hP Z X).apply_symm_apply α

/-- Vanishing of internal Yoneda classes can be tested in ambient degree-one Ext. -/
theorem forall_ext1_eq_zero_fullSubcategory_iff_subsingleton_ext (Z X : P.FullSubcategory) :
    (∀ ξ : ((ExactStructure.abelian C).fullSubcategory P hP).Ext1 Z X, ξ = 0) ↔
      Subsingleton (Ext.{w} Z.obj X.obj 1) := by
  exact (forall_ext1_eq_zero_fullSubcategory_iff_subsingleton_ext1 hP Z X).trans
    (Ext1.subsingleton_abelian_iff Z.obj X.obj)

/-- Projectivity for the induced exact structure is detected by ambient extensions
with kernel in the subcategory. -/
theorem isProjective_fullSubcategory_iff_subsingleton_ext (X : P.FullSubcategory) :
    ((ExactStructure.abelian C).fullSubcategory P hP).isProjective X ↔
      ∀ Y : P.FullSubcategory, Subsingleton (Ext.{w} X.obj Y.obj 1) := by
  rw [isProjective_fullSubcategory_iff_subsingleton_ext1]
  exact forall_congr' fun Y ↦ Ext1.subsingleton_abelian_iff X.obj Y.obj

/-- Injectivity for the induced exact structure is detected by ambient extensions
with cokernel in the subcategory. -/
theorem isInjective_fullSubcategory_iff_subsingleton_ext (X : P.FullSubcategory) :
    ((ExactStructure.abelian C).fullSubcategory P hP).isInjective X ↔
      ∀ Y : P.FullSubcategory, Subsingleton (Ext.{w} Y.obj X.obj 1) := by
  rw [isInjective_fullSubcategory_iff_subsingleton_ext1]
  exact forall_congr' fun Y ↦ Ext1.subsingleton_abelian_iff Y.obj X.obj

end TauCeti.ExactStructure
