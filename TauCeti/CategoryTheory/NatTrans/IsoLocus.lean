/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.ObjectProperty.Shift

import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# The objects at which a natural transformation is an isomorphism

Let `τ : F ⟶ G` be a natural transformation. We study the property
`CategoryTheory.NatTrans.isoLocus τ` of the objects `X` at which `τ.app X` is an isomorphism.
It is stable under retracts, it is stable under shifts if `F`, `G` and `τ` commute with the
shifts, and it is closed under the colimits that `F` and `G` preserve.

## Main declarations

* `CategoryTheory.NatTrans.isoLocus`: the objects at which a natural transformation is an
  isomorphism.
* `CategoryTheory.NatTrans.isoLocus_eq_top_iff`: a natural transformation is an isomorphism if and
  only if its isomorphism locus contains every object.
* `CategoryTheory.NatTrans.colimitsClosure_le_isoLocus_iff`: if `F` and `G` preserve the colimits
  of the given shapes, `τ` is an isomorphism on the colimit closure of a class of objects if and
  only if it is an isomorphism on the class.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D} (τ : F ⟶ G)

/-- The objects at which a natural transformation is an isomorphism. -/
def isoLocus : ObjectProperty C := fun X ↦ IsIso (τ.app X)

/-- An object is in `isoLocus τ` if and only if the component of `τ` there is an isomorphism. -/
@[simp]
lemma isoLocus_iff (X : C) : isoLocus τ X ↔ IsIso (τ.app X) := Iff.rfl

/-- A natural transformation is an isomorphism if and only if its isomorphism locus is
everything. -/
lemma isoLocus_eq_top_iff : isoLocus τ = ⊤ ↔ IsIso τ := by
  rw [isIso_iff_isIso_app, ← top_le_iff]
  exact ⟨fun h X ↦ h X trivial, fun h X _ ↦ h X⟩

instance : (isoLocus τ).IsStableUnderRetracts where
  of_retract h hY :=
    MorphismProperty.of_retract (P := .isomorphisms D) (NatTrans.retractArrowApp τ h) hY

instance (A : Type*) [AddMonoid A] [HasShift C A] [HasShift D A] [F.CommShift A] [G.CommShift A]
    [NatTrans.CommShift τ A] : (isoLocus τ).IsStableUnderShift A where
  isStableUnderShiftBy a :=
    { le_shift X hX := by
        have : IsIso (τ.app X) := hX
        rw [ObjectProperty.prop_shift_iff, isoLocus_iff, NatTrans.app_shift τ a X]
        infer_instance }

/-- The isomorphism locus of a natural transformation is closed under the colimits of a shape that
both functors preserve. -/
instance (J : Type*) [Category* J] [PreservesColimitsOfShape J F] [PreservesColimitsOfShape J G] :
    (isoLocus τ).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le X := fun ⟨h⟩ ↦ by
    have : IsIso (Functor.whiskerLeft h.diag τ) :=
      (NatTrans.isIso_iff_isIso_app _).2 h.prop_diag_obj
    exact isIso_app_coconePt_of_preservesColimit h.diag τ (Cocone.mk X h.ι) h.isColimit

/-- If both functors preserve the colimits of the given shapes, then a natural transformation is an
isomorphism on the colimit closure of a class of objects if and only if it is an isomorphism on the
class. -/
theorem colimitsClosure_le_isoLocus_iff {α : Type*} (J : α → Type*) [∀ a, Category* (J a)]
    [∀ a, PreservesColimitsOfShape (J a) F] [∀ a, PreservesColimitsOfShape (J a) G]
    {P : ObjectProperty C} : P.colimitsClosure J ≤ isoLocus τ ↔ P ≤ isoLocus τ :=
  ⟨(P.le_colimitsClosure J).trans, ObjectProperty.colimitsClosure_le⟩

end CategoryTheory.NatTrans
