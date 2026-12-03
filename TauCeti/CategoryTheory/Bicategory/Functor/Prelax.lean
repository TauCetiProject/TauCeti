/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Functor.Prelax

/-!
# Mapping 2-isomorphisms with identity and composite prelax functors

These formulas lift Mathlib's identity and composition formulas for `map₂` to
`PrelaxFunctor.map₂Iso`. They allow comparison isomorphisms to be mapped without unfolding
the hom functor or its isomorphism construction.

The congruences `PrelaxFunctor.map_congr_heq` and `PrelaxFunctor.map₂_congr_heq` map
heterogeneously equal 1- and 2-morphisms, whose endpoints agree only up to equalities of objects,
to heterogeneously equal 1- and 2-morphisms.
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

/-- A prelax functor maps heterogeneously equal 1-morphisms with equal endpoints to
heterogeneously equal 1-morphisms. -/
theorem map_congr_heq (F : PrelaxFunctor B C) {a b a' b' : B} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {f' : a' ⟶ b'} (h : f ≍ f') : F.map f ≍ F.map f' := by
  subst ha hb
  rw [eq_of_heq h]

/-- A prelax functor maps heterogeneously equal 2-morphisms with heterogeneously equal
endpoints to heterogeneously equal 2-morphisms. -/
theorem map₂_congr_heq (F : PrelaxFunctor B C) {a b a' b' : B} (ha : a = a') (hb : b = b')
    {f g : a ⟶ b} {f' g' : a' ⟶ b'} (hf : f ≍ f') (hg : g ≍ g') {η : f ⟶ g} {η' : f' ⟶ g'}
    (h : η ≍ η') : F.map₂ η ≍ F.map₂ η' := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rw [eq_of_heq h]

end CategoryTheory.PrelaxFunctor
