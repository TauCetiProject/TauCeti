/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.WithZero

/-!
# The exponential `M → Mᵐ⁰` turns finite sums into finite products

Mathlib's `WithZero.exp : M → Mᵐ⁰` is `Multiplicative.ofAdd` followed by the coercion into
`WithZero`, so it is additive-to-multiplicative (`WithZero.exp_add`). This file records the
corresponding statement for finite sums.

## Main results

* `WithZero.exp_sum`: `WithZero.exp (∑ i ∈ s, f i) = ∏ i ∈ s, WithZero.exp (f i)`.
-/

public section

namespace WithZero

variable {ι M : Type*} [AddCommMonoid M]

/-- `WithZero.exp` turns a finite sum into the product of the exponentials. -/
theorem exp_sum (s : Finset ι) (f : ι → M) :
    exp (∑ i ∈ s, f i) = ∏ i ∈ s, exp (f i) := by
  simp only [exp_eq_coe_ofAdd, ofAdd_sum]
  exact map_prod (coeMonoidHom (α := Multiplicative M)) _ s

end WithZero
