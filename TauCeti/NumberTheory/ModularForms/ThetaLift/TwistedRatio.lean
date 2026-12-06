/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
import TauCeti.Algebra.BigOperators.Intervals

/-!
# Products of twisted values

This file contains the algebraic part of the twisted-ratio calculation. A pointwise formula for
values indexed by `1 ≤ j ≤ z` gives a product formula with the power `q ^ (z ^ 2)`, since
the exponents `2 * j - 1` sum to `z ^ 2`.

## Main result

* `prod_Icc_eq_pow_sq_mul_prod_mul_prod_sq` is the critical-interval product formula.

## References

The algebraic normalization follows [ShortProof], `lsernau/grh-lean` at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`,
`New/OneLift/HeckeValues/TwistedRatio.lean`. The proofs here are independent.
-/

public section

namespace TauCeti.ThetaLift

/-- If each twisted value on `1 ≤ j ≤ z` is the base value times `q ^ (2 * j - 1)` and
the squared ratio, the product is `q ^ (z ^ 2)` times the base and squared-ratio products. -/
theorem prod_Icc_eq_pow_sq_mul_prod_mul_prod_sq {M : Type*} [CommMonoid M]
    (q : M) (Lbase ratio Ltw : ℕ → M) (z : ℕ)
    (h : ∀ j ∈ Finset.Icc 1 z,
      Ltw j = q ^ (2 * j - 1) * Lbase j * ratio j ^ 2) :
    (∏ j ∈ Finset.Icc 1 z, Ltw j) = q ^ (z ^ 2) * (∏ j ∈ Finset.Icc 1 z, Lbase j) *
      ∏ j ∈ Finset.Icc 1 z, ratio j ^ 2 := by
  rw [Finset.prod_congr rfl h, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Nat.sum_Icc_one_two_mul_sub_one]

end TauCeti.ThetaLift
