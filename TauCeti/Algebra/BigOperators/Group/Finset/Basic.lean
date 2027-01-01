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
* `Finset.sum_count_eq_countP_mem`: the multiplicities in a list of the elements of a finset `s` add
  up to the number of entries of the list lying in `s`. In Mathlib's
  `Finset.sum_filter_count_eq_countP` the sum is over the entries of the list which satisfy a
  predicate.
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

/-- The multiplicities in a list `l` of the elements of a finset `s` add up to the number of
entries of `l` lying in `s`. -/
theorem sum_count_eq_countP_mem {ι : Type*} [DecidableEq ι] (s : Finset ι) (l : List ι) :
    ∑ x ∈ s, l.count x = l.countP (· ∈ s) := by
  rw [← sum_filter_count_eq_countP]
  refine (sum_subset (fun x hx ↦ (mem_filter.mp hx).2) fun x hx hxl ↦ ?_).symm
  exact List.count_eq_zero.mpr fun h ↦ hxl (mem_filter.mpr ⟨List.mem_toFinset.mpr h, hx⟩)

end Finset
