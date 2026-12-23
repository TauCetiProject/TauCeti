/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Basic

/-!
# Roots of elements of a monoid with zero

In a monoid with zero, the powers of `0` are `0` and `1`. So an element with a power other than
`0` and `1` is nonzero, whatever the exponent.

## Main results

* `TauCeti.ne_zero_of_pow_eq`: in a monoid with zero, an element with a power equal to some
  `a ≠ 0, 1` is nonzero.
-/

public section

namespace TauCeti

/-- In a monoid with zero, an element with a power equal to some `a` other than `0` and `1` is
nonzero. The exponent may be any natural number, as `x ^ 0 = 1`. -/
theorem ne_zero_of_pow_eq {M : Type*} [MonoidWithZero M] {x a : M} {n : ℕ} (hx : x ^ n = a)
    (h0 : a ≠ 0) (h1 : a ≠ 1) : x ≠ 0 := by
  have hn : n ≠ 0 := by
    rintro rfl
    exact h1 (hx.symm.trans (pow_zero x))
  exact ne_zero_pow hn (hx.symm ▸ h0)

end TauCeti
