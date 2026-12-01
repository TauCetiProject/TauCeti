/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Factoring finite products

Collect powers with a common base, ordinary factors, and squared factors in finite products.
-/

public section

namespace Finset

/-- A finite product of `q ^ e i * f i * g i ^ 2` splits into a power of `q`, the
product of `f i`, and the product of the squares of `g i`. -/
theorem prod_eq_pow_sum_mul_prod_mul_prod_sq {α M : Type*} [CommMonoid M]
    (s : Finset α) (q : M) (e : α → ℕ) (f g F : α → M)
    (h : ∀ i ∈ s, F i = q ^ e i * f i * g i ^ 2) :
    (∏ i ∈ s, F i) =
      q ^ (∑ i ∈ s, e i) * (∏ i ∈ s, f i) * ∏ i ∈ s, g i ^ 2 := by
  calc
    (∏ i ∈ s, F i) = ∏ i ∈ s, (q ^ e i * f i * g i ^ 2) :=
      Finset.prod_congr rfl h
    _ = q ^ (∑ i ∈ s, e i) * (∏ i ∈ s, f i) * ∏ i ∈ s, g i ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

end Finset
