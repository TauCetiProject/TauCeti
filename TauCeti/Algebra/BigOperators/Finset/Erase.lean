/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Order.Interval.Finset.Defs

/-!
# Comparing finite sums and products after removing one index

Two functions on a finite type that agree away from one index and have the same sum (or product)
agree everywhere. The result applies to any cancellative commutative monoid. Separately, dividing
the product with one factor removed by the full product leaves the inverse of that factor, and
replacing the factor at `a` by `1` gives the product over `s.erase a`, with or without `a ∈ s`.
In an order with a greatest (least) element, the product over an interval `[a, ⊤]` (`[⊥, b]`) is the
product over the same interval of the subtype without that element, times the removed factor.

## Main results

* `TauCeti.eq_of_prod_eq_of_forall_ne`, `TauCeti.eq_of_sum_eq_of_forall_ne`: equality of functions
  from equality of their products (sums) and equality away from one index.
* `Finset.sum_erase_merge`, `Finset.sum_erase_merge_mul`: after removing the index `t` and adding
  the value at `t` to the value at another index `t'`, the sum is unchanged, and so is the sum of
  the products with a second function once `f t` is replaced by `f t'`.
* `Finset.prod_ite_eq_prod_erase`, `Finset.sum_ite_eq_sum_erase`: replacing the factor (term) at
  `a` by `1` (`0`) gives the product (sum) over `s.erase a`. With `Finset.sum_erase_eq_sub`, a sum
  over the indices `i ≠ a` of a finite type is the full sum minus the term at `a`.
* `Finset.prod_ite_eq_mul_prod_erase`, `Finset.sum_ite_eq_add_sum_erase`: a product (sum) over `s`
  that takes `f k` at one index `k ∈ s` and `g j` elsewhere is `f k` times (plus) the product (sum)
  of `g` over `s.erase k`.
* `Finset.prod_Ici_ne_top_mul`, `Finset.sum_Ici_ne_top_add`, `Finset.prod_Iic_ne_bot_mul`,
  `Finset.sum_Iic_ne_bot_add`: the product (sum) over the elements `x ≥ a` other than `⊤`, or
  `x ≤ a` other than `⊥`, times (plus) the value at the removed element is the product (sum) over
  all `x ≥ a`, or all `x ≤ a`.
* `Finset.prod_erase_mul_units_inv`: `(∏_{j ∈ s, j ≠ a} f j) / ∏_{j ∈ s} f j = 1 / f a` in a
  commutative monoid, when the full product and `f a` are units.
* `Finset.prod_eq_of_eq_outside_two`, `Finset.sum_eq_of_eq_outside_two`: two functions on a finite
  set that agree outside `{a, b}` and have equal products (sums) on `{a, b}` have equal products
  (sums) on the whole set.
* `Finset.prod_mul_mul_eq_prod_mul_mul_of_eq_outside_two`,
  `Finset.sum_add_add_eq_sum_add_add_of_eq_outside_two`: for distinct `a, b ∈ s` and two functions
  that agree outside `{a, b}`, the products (sums) on `s` differ only by the values at `a` and `b`.
* `Function.Injective.prod_comp_eq_prod_erase`, `Function.Injective.sum_comp_eq_sum_erase`: a
  product (sum) of `g ∘ f`, for an injection `f` onto the complement of `{i₀}`, is the product (sum)
  of `g` over `univ.erase i₀`.
* `Fintype.prod_smul_eq_smul_prod_erase_smul`, `Fintype.sum_vadd_eq_vadd_sum_erase_vadd`: scaling
  a family `x` by the product of all entries of `m` scales each `xᵢ` by `mᵢ` and by the product of
  the other entries of `m`.
* `Finset.prod_smul_sum_inv_smul`: `(∏ f) • ∑ (f k)⁻¹ • c k = ∑ (∏_{j ≠ k} f j) • c k`, that is,
  clearing the denominators of a sum with nonzero denominators `f k`.
-/

public section

namespace TauCeti

/-- **Two functions with equal products that agree away from one index are equal.** -/
@[to_additive /-- **Two functions with equal sums that agree away from one index are equal.** -/]
theorem eq_of_prod_eq_of_forall_ne {ι M : Type*} [Fintype ι] [CommMonoid M] [IsRightCancelMul M]
    {x y : ι → M} (hprod : ∏ R, x R = ∏ R, y R) {P : ι} (h : ∀ R ≠ P, x R = y R) : x = y := by
  funext R
  obtain rfl | hR := eq_or_ne R P
  · exact (Finset.prod_eq_prod_iff_single (Finset.mem_univ R) fun j _ ↦ h j).mp hprod
  · exact h R hR

end TauCeti

namespace Finset

/-- Replacing the factor at `a` by `1` in a product over `s` gives the product over `s.erase a`. -/
@[to_additive /-- Replacing the term at `a` by `0` in a sum over `s` gives the sum over
`s.erase a`. -/]
theorem prod_ite_eq_prod_erase {ι M : Type*} [CommMonoid M] [DecidableEq ι] (s : Finset ι) (a : ι)
    (f : ι → M) : (∏ i ∈ s, if i = a then 1 else f i) = ∏ i ∈ s.erase a, f i := by
  rw [← filter_ne', prod_filter]
  simp only [ne_eq, ite_not]

/-- A product over `s` of `f` at the index `k ∈ s` and `g` at the other indices is `f k` times the
product of `g` over `s.erase k`. -/
@[to_additive /-- A sum over `s` of `f` at the index `k ∈ s` and `g` at the other indices is `f k`
plus the sum of `g` over `s.erase k`. -/]
theorem prod_ite_eq_mul_prod_erase {ι M : Type*} [CommMonoid M] [DecidableEq ι] {s : Finset ι}
    {k : ι} (hk : k ∈ s) (f g : ι → M) :
    ∏ j ∈ s, (if j = k then f j else g j) = f k * ∏ j ∈ s.erase k, g j := by
  rw [prod_ite, filter_eq', filter_ne', ite_eq_left hk, prod_singleton]

/-- The product of `f` over the elements `x ≥ a` other than `⊤`, times `f ⊤`, is the product of `f`
over all `x ≥ a`. -/
@[to_additive /-- The sum of `f` over the elements `x ≥ a` other than `⊤`, plus `f ⊤`, is the sum of
`f` over all `x ≥ a`. -/]
theorem prod_Ici_ne_top_mul {α M : Type*} [CommMonoid M] [Preorder α] [OrderTop α]
    [LocallyFiniteOrderTop α] [DecidablePred fun x : α => x ≠ ⊤] (f : α → M)
    (a : {x : α // x ≠ ⊤}) : (∏ x ∈ Ici a, f x) * f ⊤ = ∏ x ∈ Ici (a : α), f x := by
  classical
  rw [subtype_Ici_eq, prod_subtype_eq_prod_filter, ← prod_erase_mul _ f (mem_Ici.2 le_top),
    ← filter_ne']
  congr!

attribute [to_dual /-- The product of `f` over the elements `x ≤ a` other than `⊥`, times `f ⊥`, is
the product of `f` over all `x ≤ a`. -/] prod_Ici_ne_top_mul

attribute [to_dual /-- The sum of `f` over the elements `x ≤ a` other than `⊥`, plus `f ⊥`, is the
sum of `f` over all `x ≤ a`. -/] sum_Ici_ne_top_add

attribute [to_additive existing] prod_Iic_ne_bot_mul

/-- **Dividing a product with one factor removed by the full product.** If `u` is a unit with
value `∏ j ∈ s, f j` and `v` is a unit with value `f a` for some `a ∈ s`, then
`(∏ j ∈ s.erase a, f j) * u⁻¹ = v⁻¹`. -/
theorem prod_erase_mul_units_inv {ι M : Type*} [CommMonoid M] [DecidableEq ι] (s : Finset ι)
    (f : ι → M) {a : ι} (h : a ∈ s) {u v : Mˣ} (hu : (u : M) = ∏ j ∈ s, f j)
    (hv : (v : M) = f a) : (∏ j ∈ s.erase a, f j) * ↑u⁻¹ = ↑v⁻¹ := by
  rw [Units.mul_inv_eq_iff_eq_mul, hu, ← mul_prod_erase s f h, ← hv, Units.inv_mul_cancel_left]

/-- Removing the index `t` and adding the value at `t` to the value at another index `t'` does not
change the sum. -/
theorem sum_erase_merge {ι M : Type*} [AddCommMonoid M] [DecidableEq ι] {A : Finset ι} {t t' : ι}
    (ht'A' : t' ∈ A.erase t) (htA : t ∈ A) (v : ι → M) :
    ∑ a ∈ A.erase t, (v a + if a = t' then v t else 0) = ∑ a ∈ A, v a := by
  rw [sum_add_distrib, ← sum_erase_add A v htA]
  simp [ht'A']

/-- Removing the index `t` and adding the coefficient at `t` to the coefficient at another index
`t'` does not change the combination of a function `f`, once `f t` is replaced by `f t'`. -/
theorem sum_erase_merge_mul {ι R : Type*} [NonUnitalNonAssocSemiring R] [DecidableEq ι]
    {A : Finset ι} {t t' : ι} (ht'A' : t' ∈ A.erase t) (v f : ι → R) :
    ∑ a ∈ A.erase t, (v a + if a = t' then v t else 0) * f a =
      ∑ a ∈ A.erase t, v a * f a + v t * f t' := by
  simp [add_mul, sum_add_distrib, ht'A']

/-- Two functions on a finite set `s` that agree outside `{a, b}` and have equal products on
`{a, b}` have equal products on `s`. -/
@[to_additive
/-- Two functions on a finite set `s` that agree outside `{a, b}` and have equal sums on
`{a, b}` have equal sums on `s`. -/]
theorem prod_eq_of_eq_outside_two {ι M : Type*} [CommMonoid M] {s : Finset ι}
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {f g : ι → M}
    (hout : ∀ i ∈ s, i ≠ a → i ≠ b → f i = g i) (hpair : f a * f b = g a * g b) :
    ∏ i ∈ s, f i = ∏ i ∈ s, g i := by
  classical
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  rw [← mul_prod_erase s f ha, ← mul_prod_erase (s.erase a) f hb',
    ← mul_prod_erase s g ha, ← mul_prod_erase (s.erase a) g hb',
    ← mul_assoc, ← mul_assoc, hpair]
  congr 1
  refine prod_congr rfl fun i hi ↦ ?_
  rw [mem_erase, mem_erase] at hi
  exact hout i hi.2.2 hi.2.1 hi.1

/-- For distinct elements `a ≠ b` of a finite set `s`, two functions that agree on `s` outside
`{a, b}` have products on `s` that differ only by their values at `a` and `b`:
`(∏ i ∈ s, f i) * (g a * g b) = (∏ i ∈ s, g i) * (f a * f b)`. -/
@[to_additive
/-- For distinct elements `a ≠ b` of a finite set `s`, two functions that agree on `s` outside
`{a, b}` have sums on `s` that differ only by their values at `a` and `b`:
`∑ i ∈ s, f i + (g a + g b) = ∑ i ∈ s, g i + (f a + f b)`. -/]
theorem prod_mul_mul_eq_prod_mul_mul_of_eq_outside_two {ι M : Type*} [CommMonoid M]
    {s : Finset ι} {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {f g : ι → M}
    (hout : ∀ i ∈ s, i ≠ a → i ≠ b → f i = g i) :
    (∏ i ∈ s, f i) * (g a * g b) = (∏ i ∈ s, g i) * (f a * f b) := by
  classical
  have hb' : b ∈ s.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  rw [← mul_prod_erase s f ha, ← mul_prod_erase (s.erase a) f hb',
    ← mul_prod_erase s g ha, ← mul_prod_erase (s.erase a) g hb',
    prod_congr rfl fun i hi ↦ hout i (mem_of_mem_erase (mem_of_mem_erase hi))
      (ne_of_mem_erase (mem_of_mem_erase hi)) (ne_of_mem_erase hi)]
  ac_rfl

end Finset

namespace Function.Injective

/-- **Reindexing a product along an injection onto the complement of one index**: if the range of
the injective map `f` is the complement of `{i₀}`, the product of `g ∘ f` is the product of `g` over
the indices other than `i₀`. -/
@[to_additive /-- **Reindexing a sum along an injection onto the complement of one index**: if the
range of the injective map `f` is the complement of `{i₀}`, the sum of `g ∘ f` is the sum of `g`
over the indices other than `i₀`. -/]
theorem prod_comp_eq_prod_erase {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [CommMonoid M] {f : ι → κ} (hf : Injective f) {i₀ : κ} (hrange : Set.range f = {i₀}ᶜ)
    (g : κ → M) : ∏ j, g (f j) = ∏ i ∈ Finset.univ.erase i₀, g i := by
  rw [← Finset.prod_image hf.injOn]
  congr 1
  ext i
  simpa [eq_comm] using Set.ext_iff.mp hrange i

end Function.Injective

namespace Finset

/-- **Clearing denominators.** The sum of the `(f k)⁻¹ • c k`, multiplied by the product of all the
nonzero denominators `f k`, is the sum of the `c k` multiplied by the products of the other
denominators. -/
theorem prod_smul_sum_inv_smul {ι K M : Type*} [DecidableEq ι] [CommGroupWithZero K]
    [AddCommMonoid M] [DistribMulAction K M] {s : Finset ι} {f : ι → K} (c : ι → M)
    (hf : ∀ k ∈ s, f k ≠ 0) :
    (∏ k ∈ s, f k) • ∑ k ∈ s, (f k)⁻¹ • c k = ∑ k ∈ s, (∏ j ∈ s.erase k, f j) • c k := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← Finset.prod_erase_mul s _ hk, mul_smul, smul_smul (f k), mul_inv_cancel₀ (hf k hk),
    one_smul]

end Finset

namespace Fintype

/-- **Scaling by a product, one factor at a time.** Scaling a family `x` by the product
`∏ k, m k` of all entries of `m` scales each `xᵢ` by `mᵢ` and by the product of the other
entries of `m`. Over a commutative ring, this writes `(∏ k, m k) • x` as `m * y`. -/
@[to_additive /-- Translating a family `x` by the sum `∑ k, m k` of all entries of `m`
translates each `xᵢ` by `mᵢ` and by the sum of the other entries of `m`. -/]
theorem prod_smul_eq_smul_prod_erase_smul {ι M α : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoid M] [SMul M α] [IsScalarTower M M α] (m : ι → M) (x : ι → α) :
    (∏ k, m k) • x = fun i ↦ m i • (∏ k ∈ Finset.univ.erase i, m k) • x i := by
  funext i
  rw [Pi.smul_apply, ← smul_assoc, smul_eq_mul, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

end Fintype
