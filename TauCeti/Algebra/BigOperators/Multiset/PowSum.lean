/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Products of powers over a multiset of exponents

For a multiset `s`, exponents `f : ι → ℕ` and an element `a` of a commutative monoid,
`∏_(i ∈ s) a^(f i) = a^(∑_(i ∈ s) f i)`. This is the multiset counterpart of
`Finset.prod_pow_eq_pow_sum`. It computes, for instance, the product `∏ᵢ a^λᵢ = a^n` over the parts
of a partition `λ` of `n`.

## Main results

* `Multiset.prod_map_pow_eq_pow_sum`: `∏_(i ∈ s) a^(f i) = a^(∑_(i ∈ s) f i)`.
-/

public section

namespace Multiset

variable {ι M : Type*} [CommMonoid M]

/-- **A product of powers is the power of the sum of the exponents**:
`∏_(i ∈ s) a^(f i) = a^(∑_(i ∈ s) f i)` for a multiset `s` and exponents `f : ι → ℕ`. -/
theorem prod_map_pow_eq_pow_sum (s : Multiset ι) (f : ι → ℕ) (a : M) :
    (s.map fun i => a ^ f i).prod = a ^ (s.map f).sum :=
  Multiset.induction_on s (by simp) fun i s ih => by simp [ih, pow_add]

end Multiset
