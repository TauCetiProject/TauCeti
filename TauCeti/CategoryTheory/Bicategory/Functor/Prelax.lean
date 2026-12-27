/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Prelax
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Extensionality and mapping 2-isomorphisms with prelax functors

Pointwise extensionality determines a prelax functor from its actions on objects, arrows,
and 2-cells.

These formulas lift Mathlib's identity and composition formulas for `map₂` to
`PrelaxFunctor.map₂Iso`. They allow comparison isomorphisms to be mapped without unfolding
the hom functor or its isomorphism construction.

The transported inverse formula `PrelaxFunctor.map₂_inv_eq_of_hom` recovers inverse preservation
from hom preservation along equalities of endpoints.

The congruence `PrelaxFunctorStruct.map₂_congr_heq` maps heterogeneously equal 2-morphisms, whose
endpoints agree only up to equalities of objects and 1-morphisms, to heterogeneously equal
2-morphisms. When a 2-hom type is subsingleton, `PrelaxFunctor.map₂_comp_map₂` identifies the
composite of two mapped 2-morphisms with the image of any 2-morphism sharing their source and
target.

For strict source and target bicategories, `PrelaxFunctor.associator_pasting_eq_iff_heq`
removes the boundary associators from a pasting equation. The equation is equivalent to
heterogeneous equality of its two interior paths; that path equality is a separate obligation.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.PrelaxFunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Mapping a power of a 2-endomorphism agrees with taking the power of its image. -/
theorem asHom_pow_map₂ (Φ : PrelaxFunctor B C) {f : a ⟶ b} (η : f ⟶ f) (r : ℕ) :
    (End.of (Φ.map₂ η) ^ r).asHom = Φ.map₂ (End.of η ^ r).asHom :=
  congrArg End.asHom (map_pow ((Φ.mapFunctor a b).mapEnd f) (End.of η) r).symm

/-- Pointwise extensionality for prelax functors. Heterogeneous equalities compare arrows
and cells whose types depend on the object map. -/
theorem hext {F G : PrelaxFunctor B C}
    (ho : ∀ a, F.obj a = G.obj a)
    (hm : ∀ {a b : B} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (h₂ : ∀ {a b : B} {f g : a ⟶ b} (α : f ⟶ g), HEq (F.map₂ α) (G.map₂ α)) :
    F = G := by
  rcases F with ⟨⟨⟨Fo, Fm⟩, F₂⟩, _, _⟩
  rcases G with ⟨⟨⟨Go, Gm⟩, G₂⟩, _, _⟩
  obtain rfl : Fo = Go := funext ho
  have hm' : @Fm = @Gm := by funext a b f; exact eq_of_heq (hm f)
  cases hm'
  have h₂' : @F₂ = @G₂ := by funext a b f g α; exact eq_of_heq (h₂ α)
  cases h₂'
  rfl

/-- The identity prelax functor fixes every 2-isomorphism. -/
@[simp]
theorem id_map₂Iso {a b : B} {f g : a ⟶ b} (η : f ≅ g) :
    (id B).map₂Iso η = η := by
  apply Iso.ext
  rw [map₂Iso_hom]
  exact PrelaxFunctorStruct.id_map₂ B η.hom

/-- A composite prelax functor maps a 2-isomorphism by mapping it successively. -/
@[simp]
theorem comp_map₂Iso (F : PrelaxFunctor B C) (G : PrelaxFunctor C D)
    {a b : B} {f g : a ⟶ b} (η : f ≅ g) :
    (F.comp G).map₂Iso η = G.map₂Iso (F.map₂Iso η) := by
  apply Iso.ext
  simp only [map₂Iso_hom]
  exact PrelaxFunctorStruct.comp_map₂ F.toPrelaxFunctorStruct G.toPrelaxFunctorStruct η.hom

/-- Preservation of an isomorphism's hom, up to endpoint equality transports, determines
preservation of its inverse with the reversed transports. -/
theorem map₂_inv_eq_of_hom (F : PrelaxFunctor B C) {a b : B} {f g : a ⟶ b}
    (i : f ≅ g) {u v : F.obj a ⟶ F.obj b} (j : u ≅ v)
    (hu : u = F.map f) (hv : F.map g = v)
    (hhom : F.map₂ i.hom = eqToHom hu.symm ≫ j.hom ≫ eqToHom hv.symm) :
    F.map₂ i.inv = eqToHom hv ≫ j.inv ≫ eqToHom hu := by
  subst hu hv
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hhom ⊢
  exact congrArg Iso.inv (Iso.ext hhom : F.map₂Iso i = j)

/-- When `f ⟶ h` is subsingleton (for instance in a locally discrete bicategory), a prelax functor
sends a composite of two `2`-morphisms `f ⟶ g ⟶ h` to the image of any `2`-morphism `f ⟶ h`. -/
@[reassoc]
lemma map₂_comp_map₂ (F : PrelaxFunctor B C) {a b : B} {f g h : a ⟶ b} [Subsingleton (f ⟶ h)]
    (η : f ⟶ g) (θ : g ⟶ h) (ι : f ⟶ h) :
    F.map₂ η ≫ F.map₂ θ = F.map₂ ι := by
  rw [← F.map₂_comp, Subsingleton.elim (η ≫ θ) ι]

section Strict

open Bicategory

variable [Bicategory.Strict B] [Bicategory.Strict C]

/-- Removing strict associator boundaries reduces a pasting equation to heterogeneous
equality of its two interior paths. -/
theorem associator_pasting_eq_iff_heq (F : PrelaxFunctor B C) {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d)
    (rightPath : F.map (f ≫ (g ≫ h)) ⟶ F.map f ≫ (F.map g ≫ F.map h))
    (leftPath : F.map ((f ≫ g) ≫ h) ⟶ (F.map f ≫ F.map g) ≫ F.map h) :
    (F.map₂ (α_ f g h).hom ≫ rightPath =
      leftPath ≫ (α_ (F.map f) (F.map g) (F.map h)).hom) ↔ rightPath ≍ leftPath := by
  have source := congrArg (fun p : a ⟶ d => F.map p) (Strict.assoc f g h)
  have target := Strict.assoc (F.map f) (F.map g) (F.map h)
  have mapped : F.map₂ (α_ f g h).hom = eqToHom source := by
    rw [Strict.associator_eqToIso, eqToIso.hom, F.map₂_eqToHom]
  have final : (α_ (F.map f) (F.map g) (F.map h)).hom = eqToHom target := by
    rw [Strict.associator_eqToIso, eqToIso.hom]
  rw [mapped, final]
  constructor
  · intro equality
    exact (eqToHom_comp_heq rightPath source).symm.trans
      ((heq_of_eq equality).trans (comp_eqToHom_heq leftPath target))
  · intro equality
    apply eq_of_heq
    exact (eqToHom_comp_heq rightPath source).trans
      (equality.trans (comp_eqToHom_heq leftPath target).symm)

end Strict

end CategoryTheory.PrelaxFunctor

namespace CategoryTheory.PrelaxFunctorStruct

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A prelax functor maps heterogeneously equal 2-morphisms with heterogeneously equal
endpoints to heterogeneously equal 2-morphisms. -/
theorem map₂_congr_heq (F : PrelaxFunctorStruct B C) {a b a' b' : B} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : f ≍ f') (hg : g ≍ g') {η : f ⟶ g} {η' : f' ⟶ g'}
    (h : η ≍ η') : F.map₂ η ≍ F.map₂ η' := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rw [eq_of_heq h]

end CategoryTheory.PrelaxFunctorStruct
