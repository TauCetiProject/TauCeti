/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.EqToHom

/-!
# Heterogeneous equality for adjunctions

This module provides heterogeneous equality lemmas for ordinary adjunctions `L ⊣ R`, including
transport along `eqToIso` on the left or right adjoint, projections of units and counits, and
heterogeneous extensionality `CategoryTheory.Adjunction.hext`.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

/-- Transporting the right adjoint of an adjunction along `eqToIso hR` gives a heterogeneously
equal adjunction. -/
theorem ofNatIsoRight_eqToIso_heq {L : C ⥤ D} {R R' : D ⥤ C} (adj : L ⊣ R) (hR : R = R') :
    HEq (adj.ofNatIsoRight (eqToIso hR)) adj := by
  subst hR
  apply heq_of_eq
  apply Adjunction.ext
  simp

/-- Transporting the left adjoint of an adjunction along `eqToIso hL` gives a heterogeneously
equal adjunction. -/
theorem ofNatIsoLeft_eqToIso_heq {L L' : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (hL : L = L') :
    HEq (adj.ofNatIsoLeft (eqToIso hL)) adj := by
  subst hL
  apply heq_of_eq
  apply Adjunction.ext
  simp

/-- Heterogeneously equal adjunctions between equal functors have heterogeneously equal units. -/
theorem unit_heq {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (hL : L₁ = L₂) (hR : R₁ = R₂)
    {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂} (hadj : HEq adj₁ adj₂) :
    HEq adj₁.unit adj₂.unit := by
  subst hL hR
  obtain rfl := eq_of_heq hadj
  rfl

/-- Heterogeneously equal adjunctions between equal functors have heterogeneously equal
counits. -/
theorem counit_heq {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (hL : L₁ = L₂) (hR : R₁ = R₂)
    {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂} (hadj : HEq adj₁ adj₂) :
    HEq adj₁.counit adj₂.counit := by
  subst hL hR
  obtain rfl := eq_of_heq hadj
  rfl

/-- Two adjunctions between equal functors are heterogeneously equal when their units are
heterogeneously equal. -/
theorem hext {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (hL : L₁ = L₂) (hR : R₁ = R₂)
    {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂} (hunit : HEq adj₁.unit adj₂.unit) :
    HEq adj₁ adj₂ := by
  subst hL hR
  exact heq_of_eq (Adjunction.ext (eq_of_heq hunit))

end CategoryTheory.Adjunction
