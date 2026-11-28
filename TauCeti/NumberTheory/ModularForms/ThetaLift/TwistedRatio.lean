/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Group.Finset.Factorization
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Products of twisted values

This file contains the algebraic part of the twisted-ratio calculation. A pointwise formula for
values indexed by `1 ≤ j ≤ z` gives a product formula with the power `q ^ (z ^ 2)`, since
the exponents `2 * j - 1` sum to `z ^ 2`. Natural subtraction is intentional. Finite-set and nested
finite-pair versions give the corresponding multiplicative factorization over families of twists.

Here `lValueProd` is the bare interval product. The separate theorem
`conductor_mul_lValueProd_eq_mul_prod_ratio_sq` retains the conductor powers outside the product
of already-squared L-values, as in the source normalization.

## Main results

* `lValueProd_eq_mul_prod_ratio_sq`: the critical-interval product formula.
* `lValueProd_eq_mul_sq_prod_ratio`: the ratio product collected before squaring.
* `conductor_mul_lValueProd_eq_mul_prod_ratio_sq`: the conductored squared-value product.
* `lValueProd_eq_mul_prod_ratio_sq_of_le`: restriction to a lower critical endpoint.
* `lValueProd_eq_lValueProd_mul_prod_Ioc`: splitting off the upper interval.

## References

The algebraic normalization follows [ShortProof], `lsernau/grh-lean` at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`,
`New/OneLift/HeckeValues/TwistedRatio.lean`. The proofs here are independent.
-/

public section

namespace TauCeti.ThetaLift

/-- The product of the values `f j` at the critical points `1 ≤ j ≤ z`. -/
def lValueProd {M : Type*} [CommMonoid M] (f : ℕ → M) (z : ℕ) : M :=
  ∏ j ∈ Finset.Icc 1 z, f j

/-- The critical-value product is the finite product over the closed critical interval. -/
theorem lValueProd_def {M : Type*} [CommMonoid M] (f : ℕ → M) (z : ℕ) :
    lValueProd f z = ∏ j ∈ Finset.Icc 1 z, f j := by
  rw [lValueProd]

/-- The critical-value product at zero is empty. -/
@[simp]
theorem lValueProd_zero {M : Type*} [CommMonoid M] (f : ℕ → M) :
    lValueProd f 0 = 1 := by simp [lValueProd]

/-- Extending the critical interval by one appends the new value. -/
@[simp]
theorem lValueProd_succ {M : Type*} [CommMonoid M] (f : ℕ → M) (z : ℕ) :
    lValueProd f (z + 1) = lValueProd f z * f (z + 1) :=
  Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le z)) f

/-- The critical-value product distributes over pointwise multiplication. -/
theorem lValueProd_mul {M : Type*} [CommMonoid M] (f g : ℕ → M) (z : ℕ) :
    lValueProd (f * g) z = lValueProd f z * lValueProd g z := by
  simp only [lValueProd, Pi.mul_apply, Finset.prod_mul_distrib]

/-- The critical-value product commutes with natural powers. -/
theorem lValueProd_pow {M : Type*} [CommMonoid M] (f : ℕ → M) (z n : ℕ) :
    lValueProd (f ^ n) z = lValueProd f z ^ n := by
  simp only [lValueProd, Pi.pow_apply, Finset.prod_pow]

/-- If each twisted value is the corresponding base value multiplied by an odd power of `q`
and the square of a ratio, then its critical-interval product has the displayed three-factor
formula. -/
theorem lValueProd_eq_mul_prod_ratio_sq {M : Type*} [CommMonoid M]
    (q : M) (Lbase ratio Ltw : ℕ → M) (z : ℕ)
    (h : ∀ j ∈ Finset.Icc 1 z,
      Ltw j = q ^ (2 * j - 1) * Lbase j * ratio j ^ 2) :
    lValueProd Ltw z = q ^ (z ^ 2) * lValueProd Lbase z *
      ∏ j ∈ Finset.Icc 1 z, ratio j ^ 2 := by
  simpa only [lValueProd, Nat.sum_Icc_one_two_mul_sub_one] using
    Finset.prod_eq_pow_sum_mul_prod_mul_prod_sq (Finset.Icc 1 z) q (fun j ↦ 2 * j - 1)
      Lbase ratio Ltw h

/-- Equivalently, the last factor in the twisted product formula is the square of the product
of the ratios. -/
theorem lValueProd_eq_mul_sq_prod_ratio {M : Type*} [CommMonoid M]
    (q : M) (Lbase ratio Ltw : ℕ → M) (z : ℕ)
    (h : ∀ j ∈ Finset.Icc 1 z,
      Ltw j = q ^ (2 * j - 1) * Lbase j * ratio j ^ 2) :
    lValueProd Ltw z = q ^ (z ^ 2) * lValueProd Lbase z *
      (∏ j ∈ Finset.Icc 1 z, ratio j) ^ 2 := by
  rw [← Finset.prod_pow]
  exact lValueProd_eq_mul_prod_ratio_sq q Lbase ratio Ltw z h

/-- If the conductor splits into `q₀ * q₁`, and each already-squared twisted value is the base
value multiplied by a squared ratio, the full twisted product is `q₁ ^ (z ^ 2)` times the base
product and the squared-ratio product. Both external conductor powers are preserved. -/
theorem conductor_mul_lValueProd_eq_mul_prod_ratio_sq {M : Type*} [CommMonoid M]
    (q₀ q₁ : M) (Lbase ratio Ltw : ℕ → M) (z : ℕ)
    (h : ∀ j ∈ Finset.Icc 1 z, Ltw j = Lbase j * ratio j ^ 2) :
    (q₀ * q₁) ^ (z ^ 2) * lValueProd Ltw z = q₁ ^ (z ^ 2) *
      (q₀ ^ (z ^ 2) * lValueProd Lbase z * ∏ j ∈ Finset.Icc 1 z, ratio j ^ 2) := by
  have hprod : lValueProd Ltw z = lValueProd Lbase z *
      ∏ j ∈ Finset.Icc 1 z, ratio j ^ 2 := by
    simp only [lValueProd]
    rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib]
  rw [hprod, mul_pow]
  ac_rfl

/-- The twisted product formula restricts from an upper endpoint `z` to any lower endpoint
`z' ≤ z`; in particular, it applies to a critical lower point satisfying `1 ≤ z' ≤ z`. -/
theorem lValueProd_eq_mul_prod_ratio_sq_of_le {M : Type*} [CommMonoid M]
    (q : M) (Lbase ratio Ltw : ℕ → M) {z' z : ℕ} (hzz : z' ≤ z)
    (h : ∀ j ∈ Finset.Icc 1 z,
      Ltw j = q ^ (2 * j - 1) * Lbase j * ratio j ^ 2) :
    lValueProd Ltw z' = q ^ (z' ^ 2) * lValueProd Lbase z' *
      ∏ j ∈ Finset.Icc 1 z', ratio j ^ 2 := by
  apply lValueProd_eq_mul_prod_ratio_sq q Lbase ratio Ltw z'
  intro j hj
  exact h j (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1,
    (Finset.mem_Icc.1 hj).2.trans hzz⟩)

/-- The critical-interval product up to `z` is the product up to `z'` times the product over
`z' < j ≤ z`. -/
theorem lValueProd_eq_lValueProd_mul_prod_Ioc {M : Type*} [CommMonoid M]
    (f : ℕ → M) {z' z : ℕ} (hz : z' ≤ z) :
    lValueProd f z = lValueProd f z' * ∏ j ∈ Finset.Ioc z' z, f j := by
  have hIcc (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n :=
    Finset.Icc_succ_left_eq_Ioc 0 n
  simpa only [lValueProd_def, hIcc] using
    (Finset.prod_Ioc_consecutive f (Nat.zero_le z') hz).symm

end TauCeti.ThetaLift
