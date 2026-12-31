/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring

/-!
# Products of powers with quadratic exponents

For an integer `p` and a natural number `n` let `e(n) = n p - n (n - 1)`. Then
`e(n + 1) = e(n) + (p - 2 n)`. For an element `t ≠ 0` of a group with zero,
`t ^ e(n) = t⁻¹ ^ (n (n - 1)) * (t ^ p) ^ n`. This file states the resulting recurrence for the
product on the right. The recurrence also holds for `t = 0`, where the product can differ from
`t ^ e(n)`.

## Main results

* `TauCeti.inv_pow_mul_zpow_pow_succ`: the step from `n` to `n + 1`.
-/

public section

namespace TauCeti

/-- The product `t⁻¹ ^ (n (n - 1)) * (t ^ p) ^ n` changes by the factor `t ^ (p - 2 n)` from `n` to
`n + 1`. -/
theorem inv_pow_mul_zpow_pow_succ {G₀ : Type*} [GroupWithZero G₀] (t : G₀) (p : ℤ) (n : ℕ) :
    t⁻¹ ^ ((n + 1) * n) * (t ^ p) ^ (n + 1) =
      t⁻¹ ^ (n * (n - 1)) * (t ^ p) ^ n * t ^ (p - 2 * n) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rcases n with _ | _ | n
    · simp
    · rcases eq_or_ne p 0 with rfl | hp
      · simp
      · simp [zero_zpow p hp]
    · simp
  · simp only [← zpow_natCast, inv_zpow', ← zpow_mul, ← zpow_add₀ ht]
    congr 1
    cases n <;> push_cast [Nat.add_sub_cancel] <;> ring

end TauCeti
