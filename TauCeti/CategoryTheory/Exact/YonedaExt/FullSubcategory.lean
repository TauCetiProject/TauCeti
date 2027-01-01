/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.YonedaExt.Map
public import TauCeti.CategoryTheory.Exact.YonedaExt.TrivialIdeal

/-!
# Extensions in an extension-closed full subcategory

Apply the action of a conflation-exact functor on Yoneda extensions to the inclusion.
Full faithfulness reflects equivalence of representatives. Extension closure puts every
ambient middle term with the prescribed endpoints in the subcategory, giving surjectivity.

The resulting equivalence is additive, and linear over any semiring acting linearly on
the ambient category. It detects projective and injective objects for the induced exact
structure by vanishing of the ambient Yoneda groups.
-/

public section

namespace TauCeti.ExactStructure

open CategoryTheory CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {E : ExactStructure C} {P : ObjectProperty C}
  [P.ContainsZero] [P.IsClosedUnderBinaryProducts] (hP : E.IsExtensionClosed P)
  {Z X : P.FullSubcategory}

namespace Ext1

/-- Inclusion detects the split class. The type of the equality uses the normal form
of the endpoints after simplification by `ObjectProperty.ι_obj`. -/
@[simp]
theorem map_ι_eq_zero_iff (ξ : (E.fullSubcategory P hP).Ext1 Z X) :
    Eq (α := E.Ext1 Z.obj X.obj) (map (isConflationExact_ι hP) ξ) 0 ↔ ξ = 0 :=
  map_eq_zero_iff (isConflationExact_ι hP) ξ

/-- Each ambient class with endpoints in the subcategory lifts to a unique internal class. -/
theorem map_ι_bijective (Z X : P.FullSubcategory) :
    Function.Bijective (map (isConflationExact_ι hP) :
      (E.fullSubcategory P hP).Ext1 Z X → E.Ext1 Z.obj X.obj) := by
  refine ⟨map_injective (isConflationExact_ι hP) Z X, ?_⟩
  intro ξ
  induction ξ using induction with
  | h e =>
    let M : P.FullSubcategory := ⟨e.obj, hP.prop_X₂ e.conflation X.property Z.property⟩
    let i : X ⟶ M := ObjectProperty.homMk e.f
    let p : M ⟶ Z := ObjectProperty.homMk e.g
    have hip : i ≫ p = 0 := P.hom_ext e.zero
    let a : (E.fullSubcategory P hP).Extension Z X :=
      ⟨M, i, p, hip, (fullSubcategory_conflation_iff hP _).mpr e.conflation⟩
    refine ⟨mk a, ?_⟩
    rw [map_mk, Extension.map_def]
    -- Inclusion projects M to e.obj and unwraps homMk on both arrows definitionally.
    -- Structure eta for Extension then recovers e.
    rfl

/-- Inclusion identifies the internal and ambient Yoneda groups in degree one. -/
noncomputable def fullSubcategoryAddEquiv (Z X : P.FullSubcategory) :
    (E.fullSubcategory P hP).Ext1 Z X ≃+ E.Ext1 Z.obj X.obj where
  toEquiv := Equiv.ofBijective _ (map_ι_bijective hP Z X)
  map_add' := map_add (isConflationExact_ι hP)

/-- The additive comparison acts by inclusion on extension classes. -/
@[simp]
theorem fullSubcategoryAddEquiv_apply (ξ : (E.fullSubcategory P hP).Ext1 Z X) :
    fullSubcategoryAddEquiv hP Z X ξ = map (isConflationExact_ι hP) ξ := (rfl)

/-- The inverse comparison recovers a class from its image under the inclusion. -/
@[simp]
theorem fullSubcategoryAddEquiv_symm_map (ξ : (E.fullSubcategory P hP).Ext1 Z X) :
    (fullSubcategoryAddEquiv hP Z X).symm (map (isConflationExact_ι hP) ξ) = ξ := by
  simpa only [fullSubcategoryAddEquiv_apply] using
    (fullSubcategoryAddEquiv hP Z X).symm_apply_apply ξ

/-- An internal representative maps back to the original ambient class. -/
@[simp]
theorem map_fullSubcategoryAddEquiv_symm (ξ : E.Ext1 Z.obj X.obj) :
    map (isConflationExact_ι hP) ((fullSubcategoryAddEquiv hP Z X).symm ξ) = ξ := by
  simpa only [fullSubcategoryAddEquiv_apply] using
    (fullSubcategoryAddEquiv hP Z X).apply_symm_apply ξ

variable (R : Type*) [Semiring R] [Linear R C]

/-- Inclusion identifies the internal and ambient Yoneda modules in degree one. -/
noncomputable def fullSubcategoryLinearEquiv (Z X : P.FullSubcategory) :
    (E.fullSubcategory P hP).Ext1 Z X ≃ₗ[R] E.Ext1 Z.obj X.obj :=
  (fullSubcategoryAddEquiv hP Z X).toLinearEquiv (map_smul (isConflationExact_ι hP))

/-- The linear comparison acts by inclusion on extension classes. -/
@[simp]
theorem fullSubcategoryLinearEquiv_apply (ξ : (E.fullSubcategory P hP).Ext1 Z X) :
    fullSubcategoryLinearEquiv hP R Z X ξ = map (isConflationExact_ι hP) ξ := (rfl)

/-- The inverse comparison does not depend on the choice of scalars. -/
@[simp]
theorem fullSubcategoryLinearEquiv_symm_apply (ξ : E.Ext1 Z.obj X.obj) :
    (fullSubcategoryLinearEquiv hP R Z X).symm ξ =
      (fullSubcategoryAddEquiv hP Z X).symm ξ := (rfl)

end Ext1

/-- Internal classes vanish precisely when the ambient Yoneda group is trivial. -/
theorem forall_ext1_eq_zero_fullSubcategory_iff_subsingleton_ext1 (Z X : P.FullSubcategory) :
    (∀ ξ : (E.fullSubcategory P hP).Ext1 Z X, ξ = 0) ↔ Subsingleton (E.Ext1 Z.obj X.obj) :=
  (subsingleton_iff_forall_eq 0).symm.trans
    (Ext1.fullSubcategoryAddEquiv hP Z X).toEquiv.subsingleton_congr

/-- Relative projectivity is detected by ambient extensions with kernel in the subcategory. -/
theorem isProjective_fullSubcategory_iff_subsingleton_ext1 (X : P.FullSubcategory) :
    (E.fullSubcategory P hP).isProjective X ↔
      ∀ Y : P.FullSubcategory, Subsingleton (E.Ext1 X.obj Y.obj) := by
  rw [isProjective_iff_forall_ext1_eq_zero]
  exact forall_congr' fun Y ↦ forall_ext1_eq_zero_fullSubcategory_iff_subsingleton_ext1 hP X Y

/-- Relative injectivity is detected by ambient extensions with cokernel in the subcategory. -/
theorem isInjective_fullSubcategory_iff_subsingleton_ext1 (X : P.FullSubcategory) :
    (E.fullSubcategory P hP).isInjective X ↔
      ∀ Y : P.FullSubcategory, Subsingleton (E.Ext1 Y.obj X.obj) := by
  rw [isInjective_iff_forall_ext1_eq_zero]
  exact forall_congr' fun Y ↦ forall_ext1_eq_zero_fullSubcategory_iff_subsingleton_ext1 hP Y X

end TauCeti.ExactStructure
