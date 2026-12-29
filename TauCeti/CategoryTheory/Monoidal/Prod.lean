/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Monoidal projections from a product

Both projections preserve the componentwise tensor and unit definitionally.
-/

public section

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Prod

variable (C₁ : Type u₁) [Category.{v₁} C₁] [MonoidalCategory C₁]
variable (C₂ : Type u₂) [Category.{v₂} C₂] [MonoidalCategory C₂]

/-- The first projection preserves the unit and tensor product by definition. -/
instance fstMonoidal : (Prod.fst C₁ C₂).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _ }

/-- The second projection preserves the unit and tensor product by definition. -/
instance sndMonoidal : (Prod.snd C₁ C₂).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso _ _ := Iso.refl _ }

@[simp] lemma fst_ε : ε (Prod.fst C₁ C₂) = 𝟙 (𝟙_ C₁) := rfl

@[simp] lemma fst_μ (X Y : C₁ × C₂) :
    μ (Prod.fst C₁ C₂) X Y = 𝟙 (X.1 ⊗ Y.1) := rfl

@[simp] lemma fst_η : η (Prod.fst C₁ C₂) = 𝟙 (𝟙_ C₁) := rfl

@[simp] lemma fst_δ (X Y : C₁ × C₂) :
    δ (Prod.fst C₁ C₂) X Y = 𝟙 (X.1 ⊗ Y.1) := rfl

@[simp] lemma snd_ε : ε (Prod.snd C₁ C₂) = 𝟙 (𝟙_ C₂) := rfl

@[simp] lemma snd_μ (X Y : C₁ × C₂) :
    μ (Prod.snd C₁ C₂) X Y = 𝟙 (X.2 ⊗ Y.2) := rfl

@[simp] lemma snd_η : η (Prod.snd C₁ C₂) = 𝟙 (𝟙_ C₂) := rfl

@[simp] lemma snd_δ (X Y : C₁ × C₂) :
    δ (Prod.snd C₁ C₂) X Y = 𝟙 (X.2 ⊗ Y.2) := rfl

end CategoryTheory.Prod
