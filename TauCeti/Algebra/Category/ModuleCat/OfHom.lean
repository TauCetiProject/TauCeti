/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Equations of linear maps in the category of modules

`ModuleCat.ofHom` takes finite sums of linear maps to sums of morphisms. A commuting square of
linear maps gives a commuting square of the corresponding morphisms `ModuleCat.ofHom` in the
category of `R`-modules. A factorization of a difference of two linear maps gives an equation of
these morphisms. The forgetful functor to abelian groups sends a morphism to the
`AddCommGrpCat.ofHom` of its linear map, so it keeps the value of the morphism at each element.

## Main results

* `ModuleCat.ofHom_sum`: `ofHom (∑ i ∈ s, f i) = ∑ i ∈ s, ofHom (f i)`.
* `ModuleCat.ofHom_comp_ofHom_eq_of_comp_eq`: if `g' ∘ₗ f = f' ∘ₗ g` then
  `ofHom f ≫ ofHom g' = ofHom g ≫ ofHom f'`.
* `ModuleCat.ofHom_eq_comp_add_of_comp_eq_sub`: if `g ∘ₗ f = s - t` then
  `ofHom s = ofHom f ≫ ofHom g + ofHom t`.
* `ModuleCat.forget₂_map_apply`: the forgetful functor to abelian groups keeps the values of a
  morphism.

## Implementation notes

The lemma on commuting squares is meant to be applied as a term
(`exact ofHom_comp_ofHom_eq_of_comp_eq h`). When the objects of the goal are, say, the
objects of a chain complex built by `ChainComplex.of` that agree with `ModuleCat.of R M` only up to
unfolding, `rw [← ModuleCat.ofHom_comp]` cannot match the goal, whereas elaborating this lemma
against it unifies the objects up to definitional unfolding.
-/

public section

open CategoryTheory

universe v u

namespace ModuleCat

variable {R : Type u} [Ring R] {M N P Q : Type v} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup P] [AddCommGroup Q] [Module R M] [Module R N] [Module R P] [Module R Q]

/-- `ModuleCat.ofHom` of a finite sum of linear maps is the sum of their `ModuleCat.ofHom`s. -/
@[simp]
theorem ofHom_sum {ι : Type*} (s : Finset ι) (f : ι → M →ₗ[R] N) :
    ofHom (∑ i ∈ s, f i) = ∑ i ∈ s, ofHom (f i) :=
  map_sum (homAddEquiv (M := of R M) (N := of R N)).symm f s

/-- A commuting square of linear maps gives a commuting square of `ModuleCat.ofHom`s. -/
theorem ofHom_comp_ofHom_eq_of_comp_eq {f : M →ₗ[R] N} {g' : N →ₗ[R] Q} {g : M →ₗ[R] P}
    {f' : P →ₗ[R] Q} (h : g' ∘ₗ f = f' ∘ₗ g) : ofHom f ≫ ofHom g' = ofHom g ≫ ofHom f' := by
  rw [← ofHom_comp, ← ofHom_comp, h]

/-- If the difference `s - t` of two linear maps is the composite `g ∘ₗ f`, then `ofHom s` is the
sum of the composite `ofHom f ≫ ofHom g` and `ofHom t`. -/
theorem ofHom_eq_comp_add_of_comp_eq_sub {f : M →ₗ[R] N} {g : N →ₗ[R] P} {s t : M →ₗ[R] P}
    (h : g ∘ₗ f = s - t) : ofHom s = ofHom f ≫ ofHom g + ofHom t := by
  rw [← ofHom_comp, h, ← ofHom_add, sub_add_cancel]

-- Not a `simp` lemma: `ModuleCat.forget₂_map` already simplifies its left side.
/-- The forgetful functor from modules to abelian groups keeps the value of a morphism at each
element. -/
theorem forget₂_map_apply {A B : ModuleCat.{v} R} (f : A ⟶ B) (x : A) :
    (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map f x = f x := by
  rw [forget₂_map, AddCommGrpCat.ofHom_apply, AddMonoidHom.coe_ofClass]

end ModuleCat
