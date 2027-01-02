/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Idempotent

/-!
# Basic identities for finite products and sums in monoids and groups

This file complements `Mathlib.Algebra.BigOperators.Group.Finset.Basic` with identities for finite
products and sums.

* `Finset.mul_prod_congr` (`Finset.add_sum_congr`): if `a * f i = a * g i` for every `i ∈ s`, then
  `a * ∏ i ∈ s, f i = a * ∏ i ∈ s, g i`.
* `Finset.prod_eq_mul_mul_of_mem` (`Finset.sum_eq_add_add_of_mem`): a product over `s` whose
  factors are `1` outside three pairwise distinct elements `a, b, c ∈ s` is `f a * f b * f c`.
* `Finset.prod_eq_pow_card_mul_prod_div` (`Finset.sum_eq_card_nsmul_add_sum_sub`): the product over
  `t` of a family equal to a constant `c` outside a subfinset `s ⊆ t` is `c ^ #t` times the product
  of `g i / c` over `s`.
* `Finset.prod_div_prod_eq_prod_div` (`Finset.sum_sub_sum_eq_sum_sub`): if two functions `a` and `b`
  into a commutative group agree on the symmetric difference of two finsets `s` and `t`, then
  `(∏ i ∈ t, b i) / (∏ i ∈ t, a i) = ∏ i ∈ s, (b i / a i)`.
* `Finset.prod_pair_of_isIdempotentElem`: if `f a` is idempotent, then
  `∏ i ∈ {a, b}, f i = f a * f b`, also when `a = b`.
* `Finset.prod_const_mul_pow_mul` (`Finset.sum_const_add_nsmul_add`): a constant factor contributes
  once per index, and the exponents of a fixed base add across the product.
-/

public section

namespace Finset

/-- If multiplying `a` by `f i` and by `g i` agrees for every `i ∈ s`, then multiplying `a` by
`∏ i ∈ s, f i` and by `∏ i ∈ s, g i` also agrees. -/
@[to_additive /-- If adding `a` to `f i` and to `g i` agrees for every `i ∈ s`, then adding `a`
to `∑ i ∈ s, f i` and to `∑ i ∈ s, g i` also agrees. -/]
theorem mul_prod_congr {ι M : Type*} [CommMonoid M] {a : M} (s : Finset ι) {f g : ι → M}
    (h : ∀ i ∈ s, a * f i = a * g i) : a * ∏ i ∈ s, f i = a * ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, ← mul_assoc, h i (mem_insert_self i s), mul_assoc,
      mul_left_comm a, ih fun j hj ↦ h j (mem_insert_of_mem hj), mul_left_comm]

/-- A product over a finset `s` whose factors are `1` outside three pairwise distinct elements
`a, b, c ∈ s` is the product of the factors at those three elements. -/
@[to_additive /-- A sum over a finset `s` whose terms vanish outside three pairwise distinct
elements `a, b, c ∈ s` is the sum of the terms at those three elements. -/]
theorem prod_eq_mul_mul_of_mem {ι M : Type*} [CommMonoid M] {s : Finset ι} {f : ι → M}
    (a b c : ι) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h₀ : ∀ x ∈ s, x ≠ a → x ≠ b → x ≠ c → f x = 1) :
    ∏ x ∈ s, f x = f a * f b * f c := by
  classical
  rw [← prod_subset (s₁ := ({a, b, c} : Finset ι)) (by grind) (by grind),
    prod_insert (by simp [hab, hac]), prod_pair hbc, ← mul_assoc]

/-- The product over `t` of a family that equals `c` outside a subfinset `s ⊆ t` is `c ^ #t` times
the product of `g i / c` over `s`. -/
@[to_additive sum_eq_card_nsmul_add_sum_sub
  /-- The sum over `t` of a family that equals `c` outside a subfinset `s ⊆ t` is `#t • c` plus
  the sum of `g i - c` over `s`. -/]
theorem prod_eq_pow_card_mul_prod_div {ι M : Type*} [CommGroup M] {s t : Finset ι}
    (hst : s ⊆ t) {g : ι → M} (c : M) (hg : ∀ i ∈ t, i ∉ s → g i = c) :
    ∏ i ∈ t, g i = c ^ #t * ∏ i ∈ s, (g i / c) := by
  rw [prod_subset hst fun i hi his ↦ by rw [hg i hi his, div_self'],
    prod_div_distrib, prod_const, mul_div_cancel]

/-- If `a` and `b` agree on `s \ t` and on `t \ s`, then the quotient of their products over `t`
equals the product of pointwise quotients over `s`. -/
@[to_additive /-- If `a` and `b` agree on `s \ t` and on `t \ s`, then the difference of their sums
over `t` equals the sum of pointwise differences over `s`. -/]
theorem prod_div_prod_eq_prod_div {ι G : Type*} [CommGroup G] {a b : ι → G}
    (s : Finset ι) {t : Finset ι}
    (hs : ∀ i ∈ s, i ∉ t → a i = b i) (ht : ∀ i ∈ t, i ∉ s → a i = b i) :
    (∏ i ∈ t, b i) / (∏ i ∈ t, a i) = ∏ i ∈ s, (b i / a i) := by
  rw [← prod_div_distrib]
  exact prod_congr_of_eq_on_inter
    (fun i hi his ↦ by rw [ht i hi his, div_self'])
    (fun i hi hit ↦ by rw [hs i hi hit, div_self'])
    fun _ _ _ ↦ rfl

/-- If `f a` is idempotent, the product of `f` over `{a, b}` is `f a * f b`, also when `a = b`. For
`a ≠ b` this is `Finset.prod_pair`, which needs no idempotence. -/
theorem prod_pair_of_isIdempotentElem {ι M : Type*} [CommMonoid M] [DecidableEq ι] {f : ι → M}
    {a : ι} (ha : IsIdempotentElem (f a)) (b : ι) : ∏ i ∈ {a, b}, f i = f a * f b := by
  obtain rfl | hab := eq_or_ne a b
  · rw [pair_eq_singleton, prod_singleton, ha.eq]
  · exact prod_pair hab

/-- In a product of factors `c * q ^ (e i) * v i`, the constants multiply to `c ^ #s`
and the powers of `q` combine by adding their exponents. -/
@[to_additive
  /-- In a sum of terms `c + e i • q + v i`, the constants add up to `#s • c` and the multiples of
  `q` combine by adding their coefficients. -/]
theorem prod_const_mul_pow_mul {ι M : Type*} [CommMonoid M] (s : Finset ι) (c q : M)
    (e : ι → ℕ) (v : ι → M) :
    ∏ i ∈ s, c * q ^ (e i) * v i = c ^ #s * q ^ (∑ i ∈ s, e i) * ∏ i ∈ s, v i := by
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum]

end Finset
