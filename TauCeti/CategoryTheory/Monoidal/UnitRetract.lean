/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.CategoryTheory.EpiMono
import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# Whiskering morphisms to and from the tensor unit

Let `I` be a retract of the unit of a monoidal category, with morphisms `i : I ⟶ 𝟙_ C` and
`p : 𝟙_ C ⟶ I` such that `i ≫ p = 𝟙 I`. Then `I ◁ i` and `I ◁ p` are inverse to each other. So `I`
is idempotent: `I ⊗ I` is isomorphic to `I`. No braiding is needed.

Let `f : A ⟶ 𝟙_ C` and `g : B ⟶ 𝟙_ C` be morphisms to the unit. If `X ◁ f` and `X ◁ g` are
isomorphisms for an object `X`, then so is `X ◁ h` for the product `h : A ⊗ B ⟶ 𝟙_ C` of `f` and
`g`. The same holds for morphisms from the unit.

## Main results

* `TauCeti.isIso_whiskerLeft_of_comp_eq_id`: `I ◁ p` is an isomorphism.
* `TauCeti.isIso_whiskerLeft_tensorHom_comp_leftUnitor_hom` and
  `TauCeti.isIso_whiskerLeft_leftUnitor_inv_comp_tensorHom`: products of morphisms to the unit and
  of morphisms from the unit.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- If `p : 𝟙_ C ⟶ I` is a retraction of a morphism `i : I ⟶ 𝟙_ C`, then `I ◁ p` is an isomorphism.
Its inverse is `I ◁ i`. -/
theorem isIso_whiskerLeft_of_comp_eq_id {I : C} {i : I ⟶ 𝟙_ C} {p : 𝟙_ C ⟶ I} (hp : i ≫ p = 𝟙 I) :
    IsIso (I ◁ p) := by
  let s : SplitMono i := ⟨p, hp⟩
  refine ⟨I ◁ i, ?_, (s.map (tensorLeft I)).id⟩
  -- After composing with the monomorphism `(ρ_ I).hom ≫ i`, the scalar `p ≫ i` moves past it.
  have : Mono i := s.mono
  rw [← cancel_mono ((ρ_ I).hom ≫ i), ← whiskerLeft_comp, whiskerLeft_scalar_comp]
  simp [reassoc_of% hp]

/-- If `X ◁ f` and `X ◁ g` are isomorphisms for morphisms `f : A ⟶ 𝟙` and `g : B ⟶ 𝟙`, then so is
`X ◁ (A ⊗ B ⟶ 𝟙)`. -/
lemma isIso_whiskerLeft_tensorHom_comp_leftUnitor_hom (X : C) {A B : C} (f : A ⟶ 𝟙_ C)
    (g : B ⟶ 𝟙_ C) [IsIso (X ◁ f)] [IsIso (X ◁ g)] :
    IsIso (X ◁ ((f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom)) := by
  have : X ◁ ((f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom) =
      (α_ X A B).inv ≫ (X ◁ f) ▷ B ≫ (α_ X (𝟙_ C) B).hom ≫ X ◁ (λ_ B).hom ≫ X ◁ g := by
    simp [MonoidalCategory.tensorHom_def, ← MonoidalCategory.whiskerLeft_comp]
  rw [this]
  infer_instance

/-- If `X ◁ f` and `X ◁ g` are isomorphisms for morphisms `f : 𝟙 ⟶ A` and `g : 𝟙 ⟶ B`, then so is
`X ◁ (𝟙 ⟶ A ⊗ B)`. -/
lemma isIso_whiskerLeft_leftUnitor_inv_comp_tensorHom (X : C) {A B : C} (f : 𝟙_ C ⟶ A)
    (g : 𝟙_ C ⟶ B) [IsIso (X ◁ f)] [IsIso (X ◁ g)] :
    IsIso (X ◁ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g))) := by
  have : X ◁ ((λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g)) =
      X ◁ g ≫ X ◁ (λ_ B).inv ≫ (α_ X (𝟙_ C) B).inv ≫ (X ◁ f) ▷ B ≫ (α_ X A B).hom := by
    simp [MonoidalCategory.tensorHom_def', ← MonoidalCategory.whiskerLeft_comp]
  rw [this]
  infer_instance

end TauCeti
