/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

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

Along the equivalence `Equiv.arrowProdEquivProdArrow` of `ι → X × Y` with `(ι → X) × (ι → Y)`,
a product over the families of pairs with prescribed values at two indices is the iterated product
over the families in each factor with the corresponding values (`Fintype.prod_arrow_prod_filter`,
additively `Fintype.sum_arrow_prod_filter`). For `ι = Fin (n + 1)` this splits a sum over the paths
of pairs between two pairs into sums over the paths of first components and of second components.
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

namespace Fintype

/-- **Paths of pairs are pairs of paths.** A family `r : ι → X × Y` with prescribed values `p` at
`i` and `q` at `j` is a family `u : ι → X` with values `p.1` and `q.1` there together with a family
`v : ι → Y` with values `p.2` and `q.2`, so a product over the former is an iterated product over
the latter. -/
@[to_additive sum_arrow_prod_filter /-- **Paths of pairs are pairs of paths.** A family
`r : ι → X × Y` with prescribed values `p` at `i` and `q` at `j` is a family `u : ι → X` with values
`p.1` and `q.1` there together with a family `v : ι → Y` with values `p.2` and `q.2`. For
`ι = Fin (n + 1)`, `i = 0` and `j = Fin.last n`, this splits a sum over the paths of pairs from `p`
to `q` into sums over paths in each factor. -/]
theorem prod_arrow_prod_filter {ι X Y M : Type*} [Fintype ι] [DecidableEq ι] [Fintype X]
    [DecidableEq X] [Fintype Y] [DecidableEq Y] [CommMonoid M] (i j : ι) (p q : X × Y)
    (g : (ι → X × Y) → M) :
    ∏ r : ι → X × Y with r i = p ∧ r j = q, g r =
      ∏ u : ι → X with u i = p.1 ∧ u j = q.1,
        ∏ v : ι → Y with v i = p.2 ∧ v j = q.2, g fun t => (u t, v t) := by
  rw [Finset.prod_filter,
    ← (Equiv.arrowProdEquivProdArrow ι (fun _ => X) (fun _ => Y)).symm.prod_comp,
    Fintype.prod_prod_type, Finset.prod_filter]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [Finset.prod_filter]
  split_ifs with hu
  · refine Finset.prod_congr rfl fun v _ => if_congr ?_ rfl rfl
    simp [Prod.ext_iff, hu.1, hu.2]
  · refine Finset.prod_eq_one fun v _ => ite_eq_right fun hr => absurd ?_ hu
    simp only [Equiv.arrowProdEquivProdArrow_symm_apply, Prod.ext_iff] at hr
    exact ⟨hr.1.1, hr.2.1⟩

end Fintype
