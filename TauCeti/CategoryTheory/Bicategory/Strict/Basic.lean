/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Heterogeneous whiskering reassociations in a strict bicategory

In a strict bicategory, the associator isomorphisms are given by equalities of
`1`-morphisms via `eqToIso`. Consequently, the bicategorical whiskering
reassociation laws hold directly as heterogeneous equalities without explicit
`eqToHom` boundary transports.

## Main results

* `TauCeti.Bicategory.Strict.comp_whiskerLeft_heq`: `(f ≫ g) ◁ η ≍ f ◁ (g ◁ η)`.
* `TauCeti.Bicategory.Strict.whiskerRight_comp_heq`: `η ▷ (g ≫ h) ≍ (η ▷ g) ▷ h`.
* `TauCeti.Bicategory.Strict.whisker_assoc_heq`: `(f ◁ η) ▷ h ≍ f ◁ (η ▷ h)`.
-/

public section

namespace TauCeti.Bicategory.Strict

open CategoryTheory CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- Left whiskering by a composite `1`-morphism is heterogeneously equal to iterated
left whiskering in any strict bicategory. -/
theorem comp_whiskerLeft_heq {a b c d : B} (f : a ⟶ b) (g : b ⟶ c)
    {h₁ h₂ : c ⟶ d} (η : h₁ ⟶ h₂) :
    (f ≫ g) ◁ η ≍ f ◁ (g ◁ η) := by
  have h := Bicategory.comp_whiskerLeft f g η
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h
  exact (conj_eqToHom_iff_heq' _ _ _ _).mp h

/-- Right whiskering by a composite `1`-morphism is heterogeneously equal to iterated
right whiskering in any strict bicategory. -/
theorem whiskerRight_comp_heq {a b c d : B} {f₁ f₂ : a ⟶ b} (η : f₁ ⟶ f₂)
    (g : b ⟶ c) (h : c ⟶ d) :
    η ▷ (g ≫ h) ≍ (η ▷ g) ▷ h := by
  have h := Bicategory.whiskerRight_comp η g h
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h
  exact (conj_eqToHom_iff_heq' _ _ _ _).mp h

/-- Left and right whiskering associate heterogeneously in any strict bicategory. -/
theorem whisker_assoc_heq {a b c d : B} (f : a ⟶ b) {g₁ g₂ : b ⟶ c} (η : g₁ ⟶ g₂)
    (h : c ⟶ d) :
    (f ◁ η) ▷ h ≍ f ◁ (η ▷ h) := by
  have h := Bicategory.whisker_assoc f η h
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv] at h
  exact (conj_eqToHom_iff_heq' _ _ _ _).mp h

end TauCeti.Bicategory.Strict
