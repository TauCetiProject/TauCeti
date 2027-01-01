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

This file complements `Mathlib.Algebra.BigOperators.Group.Finset.Basic` with five identities:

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
* `Finset.prod_range_pow_by_parts` (`Finset.sum_range_nsmul_by_parts`): if the natural numbers `f i`
  are decreasing for `i ≤ n`, then `∏ i ∈ range n, g i ^ f i` is the product of the partial products
  of `g` to the powers `f i - f (i + 1)` and of `(∏ i ∈ range n, g i) ^ f n`.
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

/-- **Products of powers by parts**, for decreasing exponents: the product of the `g i ^ f i` in
terms of the partial products of `g`, with the differences `f i - f (i + 1)` as exponents. -/
@[to_additive /-- **Summation by parts**, for decreasing natural coefficients: the sum of the
`f i • g i` in terms of the partial sums of `g`, with coefficients `f i - f (i + 1)`. -/]
theorem prod_range_pow_by_parts {M : Type*} [CommMonoid M] {f : ℕ → ℕ} {n : ℕ}
    (hf : ∀ i < n, f (i + 1) ≤ f i) (g : ℕ → M) :
    ∏ i ∈ range n, g i ^ f i =
      (∏ i ∈ range n, (∏ j ∈ range (i + 1), g j) ^ (f i - f (i + 1))) *
        (∏ j ∈ range n, g j) ^ f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih fun i hi ↦ hf i (hi.trans n.lt_succ_self), prod_range_succ _ n,
      mul_assoc, mul_assoc, ← mul_pow, ← prod_range_succ, ← pow_add,
      Nat.sub_add_cancel (hf n n.lt_succ_self)]

end Finset
