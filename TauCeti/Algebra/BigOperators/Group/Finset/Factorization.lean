/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Factoring finite products

Collect powers with a common base, ordinary factors, and squared factors in finite products.
The same factorization applies to products indexed by a finite family of finite sets.
-/

public section

namespace Finset

/-- A finite product of `q ^ e i * Lbase i * ratio i ^ 2` splits into a power of `q`, the
product of the base values, and the product of the squared ratios. -/
theorem prod_eq_pow_sum_mul_prod_mul_prod_sq {α M : Type*} [CommMonoid M]
    (s : Finset α) (q : M) (e : α → ℕ) (Lbase ratio Ltw : α → M)
    (h : ∀ i ∈ s, Ltw i = q ^ e i * Lbase i * ratio i ^ 2) :
    (∏ i ∈ s, Ltw i) =
      q ^ (∑ i ∈ s, e i) * (∏ i ∈ s, Lbase i) * ∏ i ∈ s, ratio i ^ 2 := by
  calc
    (∏ i ∈ s, Ltw i) = ∏ i ∈ s, (q ^ e i * Lbase i * ratio i ^ 2) :=
      Finset.prod_congr rfl h
    _ = q ^ (∑ i ∈ s, e i) * (∏ i ∈ s, Lbase i) * ∏ i ∈ s, ratio i ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- In the finite twisted-product factorization, the product of squared ratios is equivalently the
square of the product of ratios. -/
theorem prod_eq_pow_sum_mul_prod_mul_sq {α M : Type*} [CommMonoid M]
    (s : Finset α) (q : M) (e : α → ℕ) (Lbase ratio Ltw : α → M)
    (h : ∀ i ∈ s, Ltw i = q ^ e i * Lbase i * ratio i ^ 2) :
    (∏ i ∈ s, Ltw i) =
      q ^ (∑ i ∈ s, e i) * (∏ i ∈ s, Lbase i) * (∏ i ∈ s, ratio i) ^ 2 := by
  rw [prod_eq_pow_sum_mul_prod_mul_prod_sq s q e Lbase ratio Ltw h, Finset.prod_pow]

/-- For a finite family of finite twisted products, all inner factors can be collected into one
power of `q`, one double product of base values, and one double product of squared ratios. -/
theorem prod_prod_eq_pow_sum_mul_prod_mul_prod_sq {α β M : Type*} [CommMonoid M]
    (s : Finset α) (t : α → Finset β) (q : M) (e : α → β → ℕ)
    (Lbase ratio Ltw : α → β → M)
    (h : ∀ i ∈ s, ∀ j ∈ t i, Ltw i j = q ^ e i j * Lbase i j * ratio i j ^ 2) :
    (∏ i ∈ s, ∏ j ∈ t i, Ltw i j) = q ^ (∑ i ∈ s, ∑ j ∈ t i, e i j) *
      (∏ i ∈ s, ∏ j ∈ t i, Lbase i j) * ∏ i ∈ s, ∏ j ∈ t i, ratio i j ^ 2 := by
  calc
    (∏ i ∈ s, ∏ j ∈ t i, Ltw i j) = ∏ i ∈ s, (q ^ (∑ j ∈ t i, e i j) *
        (∏ j ∈ t i, Lbase i j) * ∏ j ∈ t i, ratio i j ^ 2) :=
      Finset.prod_congr rfl fun i hi ↦
        prod_eq_pow_sum_mul_prod_mul_prod_sq (t i) q (e i) (Lbase i) (ratio i) (Ltw i) (h i hi)
    _ = q ^ (∑ i ∈ s, ∑ j ∈ t i, e i j) *
        (∏ i ∈ s, ∏ j ∈ t i, Lbase i j) * ∏ i ∈ s, ∏ j ∈ t i, ratio i j ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end Finset
