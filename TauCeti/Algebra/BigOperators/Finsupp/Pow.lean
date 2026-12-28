/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Monomials in nonzero elements

For a family `x : ι → M₀` and exponents `γ : ι →₀ ℕ`, the monomial `∏ i, x i ^ γ i` is the product
`γ.prod fun i k ↦ x i ^ k`. In a nontrivial commutative monoid with zero without zero divisors,
this monomial is nonzero when every `x i` is.

## Main results

* `Finsupp.prod_pow_ne_zero`: a monomial in nonzero elements is nonzero.
-/

public section

namespace Finsupp

/-- A monomial `∏ i, x i ^ γ i` in nonzero elements of a nontrivial commutative monoid with zero
without zero divisors is nonzero. -/
theorem prod_pow_ne_zero {ι M₀ : Type*} [CommMonoidWithZero M₀] [Nontrivial M₀]
    [NoZeroDivisors M₀] {x : ι → M₀} (hx : ∀ i, x i ≠ 0) (γ : ι →₀ ℕ) :
    (γ.prod fun i k ↦ x i ^ k) ≠ 0 :=
  prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero _ (hx i)

end Finsupp
