/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Prelax

/-!
# Extensionality and mapping 2-isomorphisms with prelax functors

A prelax functor is determined by its actions on objects, arrows and 2-cells.
Heterogeneous equalities compare these dependent actions without manually inserting
endpoint transports. Strict 2-functor extensionality reuses this underlying-data comparison.

These formulas lift Mathlib's identity and composition formulas for `map₂` to
`PrelaxFunctor.map₂Iso`. They allow comparison isomorphisms to be mapped without unfolding
the hom functor or its isomorphism construction.

The transported inverse formula `PrelaxFunctor.map₂_inv_eq_of_hom` recovers inverse preservation
from hom preservation along equalities of endpoints.

The congruence `PrelaxFunctorStruct.map₂_congr_heq` maps heterogeneously equal 2-morphisms, whose
endpoints agree only up to equalities of objects and 1-morphisms, to heterogeneously equal
2-morphisms.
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

/-- Pointwise extensionality for prelax functors, allowing different displayed
object and arrow endpoints in the heterogeneous data equalities. -/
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
