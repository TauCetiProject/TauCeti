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
In the category of arrows, the biproduct of `f₁` and `f₂` is `biprod.map f₁ f₂`
(`CategoryTheory.Arrow.biprodBicone`, `CategoryTheory.Arrow.isBilimitBiprodBicone`).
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

namespace CategoryTheory.Arrow

open Limits

variable {C : Type*} [Category* C]

section

variable [HasZeroMorphisms C] {X₁ Y₁ X₂ Y₂ : C} [HasBinaryBiproduct X₁ X₂]
  [HasBinaryBiproduct Y₁ Y₂] (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)

/-- The inclusion of `f₁` into `biprod.map f₁ f₂`, as a morphism of arrows. -/
noncomputable abbrev biprodInl : Arrow.mk f₁ ⟶ Arrow.mk (biprod.map f₁ f₂) :=
  Arrow.homMk (biprod.inl : X₁ ⟶ X₁ ⊞ X₂) (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂) (by simp)

/-- The inclusion of `f₂` into `biprod.map f₁ f₂`, as a morphism of arrows. -/
noncomputable abbrev biprodInr : Arrow.mk f₂ ⟶ Arrow.mk (biprod.map f₁ f₂) :=
  Arrow.homMk (biprod.inr : X₂ ⟶ X₁ ⊞ X₂) (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂) (by simp)

/-- The projection of `biprod.map f₁ f₂` onto `f₁`, as a morphism of arrows. -/
noncomputable abbrev biprodFst : Arrow.mk (biprod.map f₁ f₂) ⟶ Arrow.mk f₁ :=
  Arrow.homMk biprod.fst biprod.fst (by simp)

/-- The projection of `biprod.map f₁ f₂` onto `f₂`, as a morphism of arrows. -/
noncomputable abbrev biprodSnd : Arrow.mk (biprod.map f₁ f₂) ⟶ Arrow.mk f₂ :=
  Arrow.homMk biprod.snd biprod.snd (by simp)

end

variable [Preadditive C] {X₁ Y₁ X₂ Y₂ : C} [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂]
  (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂)

/-- The arrow `biprod.map f₁ f₂`, with its inclusions and projections, as a binary bicone on the
arrows `f₁` and `f₂`. -/
-- Exposed so that the `simps` lemmas are definitional.
@[expose, simps]
noncomputable def biprodBicone : BinaryBicone (Arrow.mk f₁) (Arrow.mk f₂) where
  pt := Arrow.mk (biprod.map f₁ f₂)
  fst := biprodFst f₁ f₂
  snd := biprodSnd f₁ f₂
  inl := biprodInl f₁ f₂
  inr := biprodInr f₁ f₂

/-- The arrow `biprod.map f₁ f₂` is the biproduct of `f₁` and `f₂` in the category of arrows. -/
noncomputable def isBilimitBiprodBicone : (biprodBicone f₁ f₂).IsBilimit :=
  isBinaryBilimitOfTotal _ (Arrow.hom_ext _ _
    (biprod.total (X := X₁) (Y := X₂)) (biprod.total (X := Y₁) (Y := Y₂)))

end CategoryTheory.Arrow
