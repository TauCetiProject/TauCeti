/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi

/-!
# Reindexing products along equivalences and injections

`Fintype.prod_equiv` reindexes a product over a finite type along an equivalence. This file
iterates it: an iterated product `∏ x, ∏ y, f x y`, whose inner index type may depend on the outer
index, is unchanged when the outer index is reindexed along `e` and each inner index type `Y x`
along an equivalence with `Y' (e x)` (`Fintype.prod_equiv₂`); likewise for a four-fold product
whose three inner index types depend on the outermost index (`Fintype.prod_equiv₄`). Additively,
`Fintype.sum_equiv₂` and `Fintype.sum_equiv₄`.

An injective map `e : ι → κ` of finite types is an equivalence of `ι` with its range, so a product
over `κ` splits into the product of the values at the points `e i` and the product over the
indices outside the range of `e` (`Function.Injective.prod_comp_mul_prod_subtype_notMem_range`,
additively `Function.Injective.sum_comp_add_sum_subtype_notMem_range`). This is how a product of
factors indexed by `κ` separates the factors selected by an embedding from the remaining ones.

Right multiplication by an element reindexes a product over a finite group. For a finite group `W`
of automorphisms of `M` and a homomorphism `ψ` from `M` to a commutative monoid, the product of the
translates `ψ ∘ v`, for `v` in `W`, is therefore invariant under `W`
(`MonoidHom.prod_comp_toMonoidHom_comp_eq_self`, additively
`AddMonoidHom.sum_comp_toAddMonoidHom_comp_eq_self`).
-/

public section

namespace Fintype

variable {M : Type*} [CommMonoid M]

/-- An iterated product, the inner index type depending on the outer index, is invariant under
reindexing both indices. -/
@[to_additive /-- An iterated sum, the inner index type depending on the outer index, is
invariant under reindexing both indices. -/]
theorem prod_equiv₂ {X X' : Type*} {Y : X → Type*} {Y' : X' → Type*} [Fintype X] [Fintype X']
    [∀ x, Fintype (Y x)] [∀ x, Fintype (Y' x)] (eX : X ≃ X') (eY : ∀ x, Y x ≃ Y' (eX x))
    {f : ∀ x, Y x → M} {g : ∀ x, Y' x → M} (h : ∀ x y, f x y = g (eX x) (eY x y)) :
    ∏ x, ∏ y, f x y = ∏ x, ∏ y, g x y :=
  prod_equiv eX _ _ fun x ↦ prod_equiv (eY x) _ _ (h x)

/-- A four-fold iterated product, the three inner index types depending on the outermost index,
is invariant under reindexing all four indices. -/
@[to_additive /-- A four-fold iterated sum, the three inner index types depending on the
outermost index, is invariant under reindexing all four indices. -/]
theorem prod_equiv₄ {α α' : Type*} [Fintype α] [Fintype α'] {X Y Z : α → Type*}
    {X' Y' Z' : α' → Type*} [∀ t, Fintype (X t)] [∀ t, Fintype (Y t)] [∀ t, Fintype (Z t)]
    [∀ t, Fintype (X' t)] [∀ t, Fintype (Y' t)] [∀ t, Fintype (Z' t)] (e : α ≃ α')
    (eX : ∀ t, X t ≃ X' (e t)) (eY : ∀ t, Y t ≃ Y' (e t)) (eZ : ∀ t, Z t ≃ Z' (e t))
    {f : ∀ t, X t → Y t → Z t → M} {g : ∀ t, X' t → Y' t → Z' t → M}
    (h : ∀ t x y z, f t x y z = g (e t) (eX t x) (eY t y) (eZ t z)) :
    ∏ t, ∏ x, ∏ y, ∏ z, f t x y z = ∏ t, ∏ x, ∏ y, ∏ z, g t x y z :=
  prod_equiv₂ e eX fun t x ↦ prod_equiv₂ (eY t) (fun _ ↦ eZ t) (h t x)

end Fintype

/-- A product over a finite type `κ` splits along an injective map `e : ι → κ`: it is the product
of the values at the points `e i` times the product over the indices outside the range of `e`.
This is `Fintype.prod_subtype_mul_prod_subtype` for the range of `e`, with the product over the
range reindexed by `ι`. -/
@[to_additive /-- A sum over a finite type `κ` splits along an injective map `e : ι → κ`: it is
the sum of the values at the points `e i` plus the sum over the indices outside the range of `e`.
This is `Fintype.sum_subtype_add_sum_subtype` for the range of `e`, with the sum over the range
reindexed by `ι`. -/]
theorem Function.Injective.prod_comp_mul_prod_subtype_notMem_range {ι κ M : Type*} [Fintype ι]
    [Fintype κ] [CommMonoid M] {e : ι → κ} (he : Function.Injective e)
    [Fintype {j // j ∉ Set.range e}] (f : κ → M) :
    (∏ i, f (e i)) * ∏ j : {j // j ∉ Set.range e}, f j = ∏ j, f j := by
  classical
  convert Fintype.prod_subtype_mul_prod_subtype (· ∈ Set.range e) f
  exact Fintype.prod_equiv (Equiv.ofInjective e he) _ _ fun _ ↦ rfl

/-- **The product of the translates of a homomorphism under a finite group of automorphisms is
invariant.** If `W` is a finite group of automorphisms of `M` and `ψ` is a homomorphism from `M` to
a commutative monoid, then the product of the homomorphisms `ψ ∘ v`, for `v` in `W`, is fixed by
`W`. -/
@[to_additive /-- **The sum of the translates of an additive homomorphism under a finite group of
automorphisms is invariant.** If `W` is a finite group of automorphisms of `M` and `ψ` is an
additive homomorphism from `M` to an additive commutative monoid, then the sum of the homomorphisms
`ψ ∘ v`, for `v` in `W`, is fixed by `W`. -/]
theorem MonoidHom.prod_comp_toMonoidHom_comp_eq_self {M N : Type*} [MulOneClass M] [CommMonoid N]
    (ψ : M →* N) (W : Subgroup (MulAut M)) [Fintype W] {w : MulAut M} (hw : w ∈ W) :
    (∏ v : W, ψ.comp (v : MulAut M).toMonoidHom).comp w.toMonoidHom =
      ∏ v : W, ψ.comp (v : MulAut M).toMonoidHom := by
  refine MonoidHom.ext fun y ↦ ?_
  simp only [MonoidHom.comp_apply, prod_apply]
  exact Fintype.prod_equiv (Equiv.mulRight (⟨w, hw⟩ : W)) _ _ fun _ ↦ by simp
