/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Splitting a product at its largest nontrivial factor

Let `s` be a finite subset of a linear order. If the factors of a product over `s` at the elements
above some `y ∈ s` are trivial, the product is the factor at `y` times the product over the
elements of `s` below `y`.

This isolates the leading term of a sum whose larger terms vanish, as when signed sums over a
lacunary sequence are compared at their largest nonzero digit.

## Main results

* `Finset.prod_eq_mul_prod_filter_lt_of_forall_gt_eq_one`,
  `Finset.sum_eq_add_sum_filter_lt_of_forall_gt_eq_zero`: splitting off the largest nontrivial
  factor or term.
-/

public section

namespace Finset

/-- If every factor of `f` at an element of `s` above `y ∈ s` is trivial, the product over `s`
is `f y` times the product over the elements of `s` below `y`. -/
@[to_additive /-- If every term of `f` at an element of `s` above `y ∈ s` vanishes, the sum over
`s` is `f y` plus the sum over the elements of `s` below `y`. -/]
theorem prod_eq_mul_prod_filter_lt_of_forall_gt_eq_one {α M : Type*} [LinearOrder α]
    [CommMonoid M] {s : Finset α} {y : α} (hy : y ∈ s) {f : α → M}
    (hf : ∀ x ∈ s, y < x → f x = 1) :
    ∏ x ∈ s, f x = f y * ∏ x ∈ s with x < y, f x := by
  rw [← prod_filter_not_mul_prod_filter s (· < y)]
  congr 1
  refine prod_eq_single_of_mem y (mem_filter.2 ⟨hy, lt_irrefl y⟩) fun x hx hxy ↦ ?_
  rw [mem_filter, not_lt] at hx
  exact hf x hx.1 (hx.2.lt_of_ne' hxy)

end Finset
