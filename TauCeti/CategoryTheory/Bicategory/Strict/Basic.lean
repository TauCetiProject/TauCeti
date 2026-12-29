/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Coherence in strict bicategories

In a strict bicategory, whiskering identities involving associators reduce to
heterogeneous equalities (`HEq`) because the boundary `1`-cells coincide up to
definitional or propositional associativity. The composites of the two unitors of a `1`-cell are
equality morphisms.

## Main results

* `CategoryTheory.Bicategory.whiskerLeft_whiskerLeft_whiskerRight_heq`: left
  whiskering a doubly whiskered `2`-cell agrees heterogeneously with merging the
  two left-whiskering `1`-cells.
* `CategoryTheory.Bicategory.Strict.leftUnitor_hom_comp_rightUnitor_inv` and
  `CategoryTheory.Bicategory.Strict.rightUnitor_hom_comp_leftUnitor_inv`: the composite of one
  unitor and the inverse of the other is an equality morphism.

## References

* Mathlib's `CategoryTheory.Bicategory.Strict` strictness laws.
-/

public section

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

namespace Strict

/-- In a strict bicategory, the composite of the left unitor and the inverse right unitor of `f` is
the equality morphism between `𝟙 a ≫ f` and `f ≫ 𝟙 b`. -/
theorem leftUnitor_hom_comp_rightUnitor_inv {a b : B} (f : a ⟶ b) :
    (λ_ f).hom ≫ (ρ_ f).inv = eqToHom ((Strict.id_comp f).trans (Strict.comp_id f).symm) := by
  rw [Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_trans]

/-- In a strict bicategory, the composite of the right unitor and the inverse left unitor of `f` is
the equality morphism between `f ≫ 𝟙 b` and `𝟙 a ≫ f`. -/
theorem rightUnitor_hom_comp_leftUnitor_inv {a b : B} (f : a ⟶ b) :
    (ρ_ f).hom ≫ (λ_ f).inv = eqToHom ((Strict.comp_id f).trans (Strict.id_comp f).symm) := by
  rw [Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_trans]

end Strict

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

/-- Transported left whiskering by an identity reduces to transport of the original cell. -/
theorem conj_id_whiskerLeft {D : Type*} [Bicategory D] [Bicategory.Strict D] {x y : D}
    {f : x ⟶ x} (hf : f = 𝟙 x) {g g' k k' : x ⟶ y} (η : g ⟶ g') (h₁ : k = f ≫ g)
    (h₂ : f ≫ g' = k') (h₃ : k = g) (h₄ : g' = k') :
    eqToHom h₁ ≫ f ◁ η ≫ eqToHom h₂ = eqToHom h₃ ≫ η ≫ eqToHom h₄ := by
  subst hf h₃ h₄
  simp [Strict.leftUnitor_eqToIso]

/-- Transported right whiskering by an identity reduces to transport of the original cell. -/
theorem conj_whiskerRight_id {D : Type*} [Bicategory D] [Bicategory.Strict D] {x y : D}
    {f : y ⟶ y} (hf : f = 𝟙 y) {g g' k k' : x ⟶ y} (η : g ⟶ g') (h₁ : k = g ≫ f)
    (h₂ : g' ≫ f = k') (h₃ : k = g) (h₄ : g' = k') :
    eqToHom h₁ ≫ η ▷ f ≫ eqToHom h₂ = eqToHom h₃ ≫ η ≫ eqToHom h₄ := by
  subst hf h₃ h₄
  simp [Strict.rightUnitor_eqToIso]

end CategoryTheory.Bicategory
