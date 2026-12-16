/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Cancelling `k - 1` inverse powers against a `k`-th power

In a commutative group with zero, `(a * b) ^ k * a⁻¹ ^ (k - 1) = a * b ^ k` for every `k ≠ 0`,
with no hypothesis on `a`: for `a = 0` both sides vanish. This is the weight bookkeeping of a
dilation: if a law has the free cumulants `a⁻¹ ^ (k - 1)`, its dilation by `a * b` has the free
cumulants `a * b ^ k`, as for the Marchenko–Pastur and free Poisson laws.

Mathlib's `pow_sub_of_lt` subtracts a smaller natural-number exponent without a hypothesis on the
base; this is the corresponding statement for the exponents `k` and `k - 1`.

## Main results

* `TauCeti.mul_pow_mul_inv_pow_sub_one₀`: `(a * b) ^ k * a⁻¹ ^ (k - 1) = a * b ^ k` for `k ≠ 0`.
-/

public section

namespace TauCeti

/-- In a commutative group with zero, `(a * b) ^ k * a⁻¹ ^ (k - 1) = a * b ^ k` for every
`k ≠ 0`. No hypothesis on `a` is needed: for `a = 0` both sides vanish. -/
theorem mul_pow_mul_inv_pow_sub_one₀ {G₀ : Type*} [CommGroupWithZero G₀] (a b : G₀) {k : ℕ}
    (hk : k ≠ 0) : (a * b) ^ k * a⁻¹ ^ (k - 1) = a * b ^ k := by
  rw [mul_pow, inv_pow, mul_right_comm, ← pow_sub_of_lt _ (show k - 1 < k by omega),
    show k - (k - 1) = 1 by omega, pow_one]

end TauCeti
