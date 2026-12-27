/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Data.Nat.Factorization.Induction

/-!
# Roots of a given order from roots of prime order

In a monoid, if every element is an `ℓ`-th power for each prime divisor `ℓ` of `n ≠ 0`, then every
element is an `n`-th power: take roots along the prime factorization of `n`. So divisibility of a
monoid can be tested on prime exponents.

## Main results

* `TauCeti.surjective_pow_of_forall_prime_dvd`, `TauCeti.surjective_nsmul_of_forall_prime_dvd`:
  the `n`-th power map of a monoid is surjective if the `ℓ`-th power map is, for every prime
  `ℓ ∣ n`.
-/

public section

namespace TauCeti

/-- If the `ℓ`-th power map of a monoid is surjective for every prime divisor `ℓ` of `n ≠ 0`, then
so is the `n`-th power map. -/
@[to_additive /-- If multiplication by `ℓ` on an additive monoid is surjective for every prime
divisor `ℓ` of `n ≠ 0`, then so is multiplication by `n`. -/]
theorem surjective_pow_of_forall_prime_dvd {M : Type*} [Monoid M] {n : ℕ} (hn : n ≠ 0)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → Function.Surjective fun x : M ↦ x ^ ℓ) :
    Function.Surjective fun x : M ↦ x ^ n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => exact fun x ↦ ⟨x, pow_one x⟩
  | prime ℓ hℓ => exact h ℓ hℓ dvd_rfl
  | mul a b ha hb =>
    obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp hn
    simpa only [Function.comp_def, pow_mul] using
      (hb hb0 fun ℓ hℓ hd ↦ h ℓ hℓ (hd.mul_left a)).comp
        (ha ha0 fun ℓ hℓ hd ↦ h ℓ hℓ (hd.mul_right b))

end TauCeti
