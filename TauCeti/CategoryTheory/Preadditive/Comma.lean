/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Comma
public import Mathlib.CategoryTheory.Preadditive.Comma

/-!
# Zero objects and biproducts in comma categories

Zero objects are detected by the projections when the two functors preserve zero
morphisms. For additive functors, binary products suffice to obtain binary biproducts.
-/

public section

namespace CategoryTheory.Comma

open Limits

variable {A B : Type*} [Category* A] [Category* B]

section

variable {T : Type*} [Category* T] [HasZeroMorphisms A] [HasZeroMorphisms B]
  [HasZeroMorphisms T]

/-- For functors preserving zero morphisms, being zero is detected componentwise. -/
theorem isZero_iff {L : A ⥤ T} {R : B ⥤ T} [L.PreservesZeroMorphisms]
    [R.PreservesZeroMorphisms] (X : Comma L R) :
    IsZero X ↔ IsZero X.left ∧ IsZero X.right := by
  constructor
  · intro h
    have e : 𝟙 X = ⟨0, 0, by simp⟩ := h.eq_of_src _ _
    exact ⟨(IsZero.iff_id_eq_zero _).mpr (congrArg CommaMorphism.left e),
      (IsZero.iff_id_eq_zero _).mpr (congrArg CommaMorphism.right e)⟩
  · rintro ⟨hl, hr⟩
    exact ⟨fun Y ↦ ⟨⟨⟨0, 0, by simp⟩, fun f ↦
      hom_ext _ _ (hl.eq_of_src _ _) (hr.eq_of_src _ _)⟩⟩,
      fun Y ↦ ⟨⟨⟨0, 0, by simp⟩, fun f ↦
        hom_ext _ _ (hl.eq_of_tgt _ _) (hr.eq_of_tgt _ _)⟩⟩⟩

end

variable [Preadditive A] [Preadditive B]

/-- Binary products in the two source categories give binary biproducts in the comma
category of two additive functors. -/
instance hasBinaryBiproducts {T : Type*} [Category* T] [Preadditive T]
    (L : A ⥤ T) (R : B ⥤ T) [L.Additive] [R.Additive]
    [HasBinaryProducts A] [HasBinaryProducts B] : HasBinaryBiproducts (Comma L R) :=
  .of_hasBinaryProducts

end CategoryTheory.Comma
