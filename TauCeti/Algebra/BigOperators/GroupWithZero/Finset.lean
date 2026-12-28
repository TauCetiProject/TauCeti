/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.NeZero

/-!
# Nonzero and zero finite products

In a nontrivial commutative monoid with zero without zero divisors, a finite product of nonzero
factors is nonzero (`Finset.prod_ne_zero_iff`). This file records that fact as a `NeZero`
instance, the product counterpart of Mathlib's `NeZero.mul` and `NeZero.pow`, so that for example
`ZMod (∏ i, q i)` is known to be finite as soon as every modulus `q i` is.

Conversely, a product of powers of `0` vanishes as soon as one exponent is nonzero.

## Main results

* `NeZero.finsetProd`: `NeZero (∏ i ∈ s, f i)` whenever `NeZero (f i)` for every `i`.
* `Finset.prod_zero_pow_eq_zero_of_ne_zero`: `∏ i, 0 ^ ν i = 0` for a nonzero multi-index `ν`.
-/

public section

namespace NeZero

/-- A finite product of nonzero factors in a nontrivial commutative monoid with zero without zero
divisors is nonzero. -/
instance finsetProd {ι M₀ : Type*} [CommMonoidWithZero M₀] [Nontrivial M₀] [NoZeroDivisors M₀]
    {f : ι → M₀} [∀ i, NeZero (f i)] {s : Finset ι} : NeZero (∏ i ∈ s, f i) :=
  ⟨Finset.prod_ne_zero_iff.2 fun i _ ↦ NeZero.ne (f i)⟩

end NeZero

namespace Finset

/-- A product of powers of `0` over a finite type vanishes when the family of exponents `ν` is not
identically zero. -/
@[simp]
theorem prod_zero_pow_eq_zero_of_ne_zero {ι M₀ : Type*} [Fintype ι] [CommMonoidWithZero M₀]
    {ν : ι → ℕ} (hν : ν ≠ 0) : ∏ i, (0 : M₀) ^ ν i = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hν
  exact prod_eq_zero (mem_univ i) (zero_pow hi)

end Finset
