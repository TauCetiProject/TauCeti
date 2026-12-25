/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism

/-!
# Categorical quotients by group actions

Let a group `G` act on an object `X` of a category `C` by automorphisms, `ρ : G →* Aut X`. A
morphism `q : X ⟶ Y` is a *categorical quotient* of `X` by `G` when it is `G`-invariant and every
`G`-invariant morphism out of `X` factors uniquely through `q`
(`TauCeti.CategoryTheory.IsCategoricalQuotient`). Such a `q` is an epimorphism, and two categorical
quotients of the same action are isomorphic, compatibly with the quotient morphisms
(`TauCeti.CategoryTheory.IsCategoricalQuotient.iso`).

## Main definitions

* `TauCeti.CategoryTheory.IsCategoricalQuotient ρ q`: `q` is a categorical quotient of the action
  `ρ`.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.desc`: the factorisation of an invariant morphism.
* `TauCeti.CategoryTheory.IsCategoricalQuotient.iso`: uniqueness of categorical quotients.

## Main results

* `TauCeti.CategoryTheory.IsCategoricalQuotient.hom_ext`,
  `TauCeti.CategoryTheory.IsCategoricalQuotient.eq_desc`: a morphism out of the quotient is
  determined by its composite with the quotient morphism.
-/

public section

open CategoryTheory

universe v u w

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {G : Type w} [Monoid G] {X Y Y' : C}

/-- A morphism `q : X ⟶ Y` is a **categorical quotient** of `X` by an action `ρ` of `G` when it is
`G`-invariant and every `G`-invariant morphism out of `X` factors uniquely through it. -/
structure IsCategoricalQuotient (ρ : G →* Aut X) (q : X ⟶ Y) : Prop where
  /-- The quotient morphism is invariant. -/
  asIso_hom_comp (g : G) : (ρ g).asIso.hom ≫ q = q
  /-- Every invariant morphism factors uniquely through the quotient morphism. -/
  existsUnique_comp_eq ⦃Z : C⦄ (f : X ⟶ Z) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) :
    ∃! f' : Y ⟶ Z, q ≫ f' = f

namespace IsCategoricalQuotient

attribute [reassoc] asIso_hom_comp

variable {ρ : G →* Aut X} {q : X ⟶ Y} (h : IsCategoricalQuotient ρ q)

include h

/-- A categorical quotient is an epimorphism. -/
theorem epi : Epi q where
  left_cancellation _ b hab :=
    (h.existsUnique_comp_eq (q ≫ b) fun g ↦ h.asIso_hom_comp_assoc g b).unique hab rfl

/-- Morphisms out of a categorical quotient are equal when their composites with the quotient
morphism are. -/
theorem hom_ext {Z : C} {a b : Y ⟶ Z} (hab : q ≫ a = q ≫ b) : a = b :=
  h.epi.left_cancellation a b hab

/-- The factorisation of an invariant morphism through a categorical quotient. -/
noncomputable def desc {Z : C} (f : X ⟶ Z) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) : Y ⟶ Z :=
  (h.existsUnique_comp_eq f hf).choose

/-- The factorisation of an invariant morphism composes with the quotient to that morphism. -/
@[reassoc (attr := simp)]
theorem comp_desc {Z : C} (f : X ⟶ Z) (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) :
    q ≫ h.desc f hf = f :=
  (h.existsUnique_comp_eq f hf).choose_spec.1

/-- A morphism through which an invariant morphism factors is its factorisation `desc`. -/
theorem eq_desc {Z : C} {f : X ⟶ Z} (hf : ∀ g, (ρ g).asIso.hom ≫ f = f) {f' : Y ⟶ Z}
    (hf' : q ≫ f' = f) : f' = h.desc f hf :=
  h.hom_ext (hf'.trans (h.comp_desc f hf).symm)

/-- **Categorical quotients are unique**: two categorical quotients of the same action are
isomorphic, compatibly with the quotient morphisms (`comp_iso_hom`, `comp_iso_inv`). -/
noncomputable def iso {q' : X ⟶ Y'} (h' : IsCategoricalQuotient ρ q') : Y ≅ Y' where
  hom := h.desc q' h'.asIso_hom_comp
  inv := h'.desc q h.asIso_hom_comp
  hom_inv_id := h.hom_ext (by simp)
  inv_hom_id := h'.hom_ext (by simp)

/-- The comparison isomorphism carries the first quotient morphism to the second. -/
@[reassoc (attr := simp)]
theorem comp_iso_hom {q' : X ⟶ Y'} (h' : IsCategoricalQuotient ρ q') : q ≫ (h.iso h').hom = q' :=
  h.comp_desc q' h'.asIso_hom_comp

/-- The inverse of the comparison isomorphism carries the second quotient morphism to the first. -/
@[reassoc (attr := simp)]
theorem comp_iso_inv {q' : X ⟶ Y'} (h' : IsCategoricalQuotient ρ q') : q' ≫ (h.iso h').inv = q :=
  h'.comp_desc q h.asIso_hom_comp

/-- Composing a categorical quotient with an isomorphism gives a categorical quotient. -/
theorem comp_iso (e : Y ≅ Y') : IsCategoricalQuotient ρ (q ≫ e.hom) where
  asIso_hom_comp g := h.asIso_hom_comp_assoc g e.hom
  existsUnique_comp_eq Z f hf := ⟨e.inv ≫ h.desc f hf, by simp, fun f' hf' ↦
    e.eq_inv_comp.mpr (h.eq_desc hf ((Category.assoc _ _ _).symm.trans hf'))⟩

end IsCategoricalQuotient

end TauCeti.CategoryTheory
