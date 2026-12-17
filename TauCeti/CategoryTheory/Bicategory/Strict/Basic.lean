/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Whiskering coherence in strict bicategories

In a strict bicategory, whiskering identities involving associators reduce to
heterogeneous equalities (`HEq`) because the boundary `1`-cells coincide up to
definitional or propositional associativity.

## Main results

* `CategoryTheory.Bicategory.whiskerLeft_whiskerLeft_whiskerRight_heq`: left
  whiskering a doubly whiskered `2`-cell agrees heterogeneously with merging the
  two left-whiskering `1`-cells.

## References

* Mathlib's `CategoryTheory.Bicategory.Strict` strictness laws.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- In a strict bicategory, left whiskering a doubly whiskered `2`-cell agrees
heterogeneously with merging the two left-whiskering `1`-cells. -/
theorem whiskerLeft_whiskerLeft_whiskerRight_heq {a b c d e : B}
    (p : a ⟶ b) (q : b ⟶ c) {u v : c ⟶ d} (α : u ⟶ v) (r : d ⟶ e) :
    p ◁ ((q ◁ α) ▷ r) ≍ ((p ≫ q) ◁ α) ▷ r := by
  rw [whisker_assoc_symm]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rw [comp_whiskerLeft_symm]
  simp only [comp_whiskerRight, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_whiskerRight, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff, heq_eq_eq]

/-- Left and right whiskering commute heterogeneously in a strict bicategory. -/
theorem whisker_assoc_heq {a b c d : B}
    (p : a ⟶ b) {q₁ q₂ : b ⟶ c} (α : q₁ ⟶ q₂) (r : c ⟶ d) :
    HEq ((p ◁ α) ▷ r) (p ◁ (α ▷ r)) := by
  rw [Bicategory.whisker_assoc]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  rfl

/-- Iterated right whiskering agrees heterogeneously with whiskering by the composite. -/
theorem whiskerRight_comp_heq {a b c d : B}
    {p₁ p₂ : a ⟶ b} (α : p₁ ⟶ p₂) (q : b ⟶ c) (r : c ⟶ d) :
    HEq ((α ▷ q) ▷ r) (α ▷ (q ≫ r)) := by
  rw [Bicategory.whiskerRight_comp]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rfl

/-- Iterated left whiskering agrees heterogeneously with whiskering by the composite. -/
theorem comp_whiskerLeft_heq {a b c d : B}
    (p : a ⟶ b) (q : b ⟶ c) {r₁ r₂ : c ⟶ d} (α : r₁ ⟶ r₂) :
    HEq (p ◁ (q ◁ α)) ((p ≫ q) ◁ α) := by
  rw [Bicategory.comp_whiskerLeft]
  simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  rfl

/-- Precomposition by a composite is the composite of the precomposition functors. -/
theorem precomp_comp_eq {a b c : B} (d : B) (r' : a ⟶ b) (s : b ⟶ c) :
    precomp d (r' ≫ s) = precomp d s ⋙ precomp d r' := by
  refine CategoryTheory.Functor.ext (fun p ↦ Strict.assoc r' s p) fun p q α ↦ ?_
  apply eq_of_heq
  dsimp only [Functor.comp_map, Bicategory.precomp_map]
  erw [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff]
  exact (comp_whiskerLeft_heq r' s α).symm

end CategoryTheory.Bicategory
