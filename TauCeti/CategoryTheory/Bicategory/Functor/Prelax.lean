/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Prelax
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Mapping 2-isomorphisms with prelax functors

These formulas lift Mathlib's identity and composition formulas for `map₂` to
`PrelaxFunctor.map₂Iso`. They allow comparison isomorphisms to be mapped without unfolding
the hom functor or its isomorphism construction.

The transported inverse formula `PrelaxFunctor.map₂_inv_eq_of_hom` recovers inverse preservation
from hom preservation along equalities of endpoints.

The congruence `PrelaxFunctorStruct.map₂_congr_heq` maps heterogeneously equal 2-morphisms, whose
endpoints agree only up to equalities of objects and 1-morphisms, to heterogeneously equal
2-morphisms, `PrelaxFunctor.map₂_eqToHom_comp_heq` and `PrelaxFunctor.map₂_eqToHom_comp_eqToHom_heq`
cancel equality transports inside `map₂` up to heterogeneous equality, `PrelaxFunctor.comp_obj_eq`,
`PrelaxFunctor.comp_map_heq`, and `PrelaxFunctor.comp_map₂_heq` extract pointwise consequences of a
prelax composition equation, and `PrelaxFunctor.hext` provides pointwise extensionality for prelax
functors.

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

/-- Canceling a left `eqToHom` transport inside `PrelaxFunctor.map₂` yields a heterogeneously
equal `2`-morphism. -/
theorem map₂_eqToHom_comp_heq (F : PrelaxFunctor B C) {a b : B} {f g h : a ⟶ b}
    (hf : f = g) (α : g ⟶ h) :
    HEq (F.map₂ (eqToHom hf ≫ α)) (F.map₂ α) := by
  rw [F.map₂_comp, F.map₂_eqToHom]
  exact eqToHom_comp_heq _ _

/-- Canceling left and right `eqToHom` transports inside `PrelaxFunctor.map₂` yields a
heterogeneously equal `2`-morphism. -/
theorem map₂_eqToHom_comp_eqToHom_heq (F : PrelaxFunctor B C) {a b : B} {f₁ f₂ g₁ g₂ : a ⟶ b}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : f₂ ⟶ g₁) :
    HEq (F.map₂ (eqToHom hf ≫ α ≫ eqToHom hg)) (F.map₂ α) := by
  rw [F.map₂_comp, F.map₂_comp, F.map₂_eqToHom, F.map₂_eqToHom]
  exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

/-- Pointwise extensionality for prelax functors. Heterogeneous equalities allow the object
and arrow maps to be compared without manually transporting 2-cells. -/
theorem hext {F G : PrelaxFunctor B C}
    (h_obj : ∀ a, F.obj a = G.obj a)
    (h_map : ∀ {a b : B} (f : a ⟶ b), HEq (F.map f) (G.map f))
    (h_map₂ : ∀ {a b : B} {f g : a ⟶ b} (α : f ⟶ g), HEq (F.map₂ α) (G.map₂ α)) :
    F = G := by
  rcases F with ⟨⟨⟨Fo, Fm⟩, F₂⟩, _, _⟩
  rcases G with ⟨⟨⟨Go, Gm⟩, G₂⟩, _, _⟩
  obtain rfl : Fo = Go := funext h_obj
  have hm : @Fm = @Gm := by
    funext a b f
    exact eq_of_heq (h_map f)
  cases hm
  have h₂ : @F₂ = @G₂ := by
    funext a b f g α
    exact eq_of_heq (h_map₂ α)
  cases h₂
  rfl

/-- An equation between a composite prelax functor and another prelax functor yields the
pointwise object equation. -/
theorem comp_obj_eq {G : PrelaxFunctor B C} {F : PrelaxFunctor C D} {H : PrelaxFunctor B D}
    (hcomp : G.comp F = H) (x : B) :
    F.obj (G.obj x) = H.obj x :=
  congrArg (fun K : PrelaxFunctor B D ↦ K.obj x) hcomp

/-- An equation between a composite prelax functor and another prelax functor yields
heterogeneous equality of the `1`-cell maps. -/
theorem comp_map_heq {G : PrelaxFunctor B C} {F : PrelaxFunctor C D} {H : PrelaxFunctor B D}
    (hcomp : G.comp F = H) {x y : B} (f : x ⟶ y) :
    HEq (F.map (G.map f)) (H.map f) :=
  congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map f) hcomp

/-- An equation between a composite prelax functor and another prelax functor yields
heterogeneous equality of the `2`-cell maps. -/
theorem comp_map₂_heq {G : PrelaxFunctor B C} {F : PrelaxFunctor C D} {H : PrelaxFunctor B D}
    (hcomp : G.comp F = H) {x y : B} {f g : x ⟶ y} (η : f ⟶ g) :
    HEq (F.map₂ (G.map₂ η)) (H.map₂ η) :=
  congr_arg_heq (fun K : PrelaxFunctor B D ↦ K.map₂ η) hcomp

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
