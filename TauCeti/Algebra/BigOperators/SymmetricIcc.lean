/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Interval
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Products over the integer intervals `[-N, N]` and `[1 - N, N]`

Products (and sums) over the symmetric integer interval `Icc (-(N : ℤ)) N` and over the interval
`Icc (1 - (N : ℤ)) N`, which is symmetric about `1 / 2`, regrouped into the pairs of indices that
are exchanged by the symmetry. The codomain is any commutative monoid.

## Main results

* `Finset.prod_Icc_neg_natCast_succ`, `Finset.prod_Icc_one_sub_natCast_succ`: enlarging `N` by one
  multiplies the product by the two new factors.
* `Finset.prod_Icc_neg_natCast_eq_mul_prod_range`: the product over `Icc (-(N : ℤ)) N` is `f 0`
  times the product over `k < N` of the pairs `f (-(k + 1)) * f (k + 1)`.
* `Finset.prod_Icc_one_sub_natCast_eq_prod_range`: the product over `Icc (1 - (N : ℤ)) N` is the
  product over `k < N` of the pairs `f (-k) * f (k + 1)`.
* `Finset.prod_Icc_neg_natCast_eq_mul_prod_Icc_one_sub`: the product over `Icc (-(N : ℤ)) N` is
  `f (-N)` times the product over `Icc (1 - (N : ℤ)) N`.
-/

public section

namespace Finset

variable {M : Type*} [CommMonoid M]

/-- The product over `Icc (-(N + 1)) (N + 1)` is the product over `Icc (-N) N` times the two new
factors. This is `Finset.prod_Icc_succ_eq_mul_endpoints` for a commutative monoid. -/
@[to_additive /-- The sum over `Icc (-(N + 1)) (N + 1)` is the sum over `Icc (-N) N` plus the two
new terms. This is `Finset.sum_Icc_succ_eq_add_endpoints` for an additive commutative monoid. -/]
theorem prod_Icc_neg_natCast_succ (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (-((N : ℤ) + 1)) ((N : ℤ) + 1), f n =
      (∏ n ∈ Icc (-(N : ℤ)) N, f n) * (f (-((N : ℤ) + 1)) * f ((N : ℤ) + 1)) := by
  rw [Icc_succ_succ, prod_union (by simp), prod_pair (by omega)]

/-- The product over `Icc (1 - (N + 1)) (N + 1)` is the product over `Icc (1 - N) N` times the two
new factors `f (-N)` and `f (N + 1)`. -/
@[to_additive /-- The sum over `Icc (1 - (N + 1)) (N + 1)` is the sum over `Icc (1 - N) N` plus
the two new terms `f (-N)` and `f (N + 1)`. -/]
theorem prod_Icc_one_sub_natCast_succ (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (1 - ((N : ℤ) + 1)) ((N : ℤ) + 1), f n =
      (∏ n ∈ Icc (1 - (N : ℤ)) N, f n) * (f (-(N : ℤ)) * f ((N : ℤ) + 1)) := by
  have h : Icc (1 - ((N : ℤ) + 1)) ((N : ℤ) + 1) =
      Icc (1 - (N : ℤ)) N ∪ {-(N : ℤ), (N : ℤ) + 1} := by
    ext n
    simp only [mem_Icc, mem_union, mem_insert, mem_singleton]
    omega
  rw [h, prod_union (by simp [disjoint_left]; omega), prod_pair (by omega)]

/-- The product over the symmetric interval `Icc (-N) N` is `f 0` times the product of the pairs
`f (-(k + 1)) * f (k + 1)` over `k < N`. -/
@[to_additive /-- The sum over the symmetric interval `Icc (-N) N` is `f 0` plus the sum of the
pairs `f (-(k + 1)) + f (k + 1)` over `k < N`. -/]
theorem prod_Icc_neg_natCast_eq_mul_prod_range (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (-(N : ℤ)) N, f n =
      f 0 * ∏ k ∈ range N, (f (-((k : ℤ) + 1)) * f ((k : ℤ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.cast_succ, prod_Icc_neg_natCast_succ, ih, prod_range_succ, mul_assoc]

/-- The product over the interval `Icc (1 - N) N` is the product of the pairs `f (-k) * f (k + 1)`
over `k < N`. -/
@[to_additive /-- The sum over the interval `Icc (1 - N) N` is the sum of the pairs
`f (-k) + f (k + 1)` over `k < N`. -/]
theorem prod_Icc_one_sub_natCast_eq_prod_range (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (1 - (N : ℤ)) N, f n = ∏ k ∈ range N, (f (-(k : ℤ)) * f ((k : ℤ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.cast_succ, prod_Icc_one_sub_natCast_succ, ih, prod_range_succ]

/-- The product over `Icc (-N) N` is `f (-N)` times the product over `Icc (1 - N) N`. -/
@[to_additive /-- The sum over `Icc (-N) N` is `f (-N)` plus the sum over `Icc (1 - N) N`. -/]
theorem prod_Icc_neg_natCast_eq_mul_prod_Icc_one_sub (f : ℤ → M) (N : ℕ) :
    ∏ n ∈ Icc (-(N : ℤ)) N, f n = f (-(N : ℤ)) * ∏ n ∈ Icc (1 - (N : ℤ)) N, f n := by
  have h : Icc (-(N : ℤ)) N = insert (-(N : ℤ)) (Icc (1 - (N : ℤ)) N) := by
    ext n
    simp only [mem_Icc, mem_insert]
    omega
  rw [h, prod_insert (by simp only [mem_Icc]; omega)]

end Finset
