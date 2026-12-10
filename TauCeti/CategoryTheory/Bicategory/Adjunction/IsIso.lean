/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Adj.Hom
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Invertible units and counits of bicategorical adjunctions

Invertibility of the unit or counit is independent of the chosen adjunction on isomorphic
left adjoints. Both properties are preserved by composition and hold for identity adjunctions.
These facts allow fully faithful left and right adjoints, and the corresponding inclusion and
cover conditions in equipments, to be compared across choices of adjoint data.

The comparison uses Mathlib's conjugacy correspondence for adjunctions and the unit and counit
equations for conjugate pairs in `CategoryTheory.Bicategory.Adj.Hom₂`.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

section Comparison

variable {f₁ f₂ : a ⟶ b} {g₁ g₂ : b ⟶ a}

/-- Invertibility of the unit is unchanged when the left adjoint is replaced by an isomorphic
one, regardless of the chosen right adjoints and adjunction data. -/
theorem isIso_unit_iff_of_iso (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) (e : f₁ ≅ f₂) :
    IsIso adj₁.unit ↔ IsIso adj₂.unit := by
  let φ : Adj.Hom₂ (a := Adj.mk a) (b := Adj.mk b) (.mk adj₁) (.mk adj₂) :=
    { τl := e.hom
      τr := conjugateEquiv adj₂ adj₁ e.hom }
  rw [← isIso_comp_right_iff adj₁.unit (e.hom ▷ g₁), φ.unit,
    isIso_comp_right_iff]

/-- Invertibility of the counit is unchanged when the left adjoint is replaced by an isomorphic
one, regardless of the chosen right adjoints and adjunction data. -/
theorem isIso_counit_iff_of_iso (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂) (e : f₁ ≅ f₂) :
    IsIso adj₁.counit ↔ IsIso adj₂.counit := by
  let φ : Adj.Hom₂ (a := Adj.mk a) (b := Adj.mk b) (.mk adj₁) (.mk adj₂) :=
    { τl := e.hom
      τr := conjugateEquiv adj₂ adj₁ e.hom }
  rw [← isIso_comp_left_iff (φ.τr ▷ f₁) adj₁.counit, φ.counit,
    isIso_comp_left_iff]

end Comparison

section Composition

variable {f₁ : a ⟶ b} {g₁ : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}

/-- The composite of two adjunctions with invertible units has an invertible unit. -/
instance isIso_comp_unit (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂)
    [IsIso adj₁.unit] [IsIso adj₂.unit] : IsIso (adj₁.comp adj₂).unit := by
  rw [comp_unit, compUnit_eq]
  infer_instance

/-- The composite of two adjunctions with invertible counits has an invertible counit. -/
instance isIso_comp_counit (adj₁ : f₁ ⊣ g₁) (adj₂ : f₂ ⊣ g₂)
    [IsIso adj₁.counit] [IsIso adj₂.counit] : IsIso (adj₁.comp adj₂).counit := by
  rw [comp_counit, compCounit_eq]
  infer_instance

end Composition

/-- The identity adjunction has an invertible unit. -/
instance isIso_id_unit (a : B) : IsIso (Adjunction.id a).unit :=
  inferInstanceAs (IsIso (ρ_ (𝟙 a)).inv)

/-- The identity adjunction has an invertible counit. -/
instance isIso_id_counit (a : B) : IsIso (Adjunction.id a).counit :=
  inferInstanceAs (IsIso (ρ_ (𝟙 a)).hom)

end CategoryTheory.Bicategory.Adjunction
