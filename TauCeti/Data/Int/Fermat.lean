/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic

/-!
# A consequence of Fermat's little theorem for integers

For a prime `p` and integers `a` and `b` with `p ∤ b`, Fermat's little theorem gives
`b ^ (p - 1) ≡ 1` and `a ^ p ≡ a` modulo `p`, so `p` divides `a * b ^ (p - 1) - a ^ p`. This is
the integrality statement behind the value `(t - t ^ p) / p` of the additive `p`-derivation of `ℚ`
at a rational `t = a / b` with `p ∤ b`: that value is `(a * b ^ (p - 1) - a ^ p) / (p * b ^ p)`.

## Main results

* `TauCeti.Int.natCast_dvd_mul_pow_sub_pow`: `p ∣ a * b ^ (p - 1) - a ^ p` when `p ∤ b`.
-/

public section

namespace TauCeti.Int

/-- If the prime `p` does not divide the integer `b`, then `p` divides `a * b ^ (p - 1) - a ^ p`,
by Fermat's little theorem. -/
theorem natCast_dvd_mul_pow_sub_pow {p : ℕ} [Fact p.Prime] {a b : ℤ} (hb : ¬ (p : ℤ) ∣ b) :
    (p : ℤ) ∣ a * b ^ (p - 1) - a ^ p := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hb' : (b : ZMod p) ≠ 0 := fun h ↦ hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h)
  push_cast
  rw [ZMod.pow_card_sub_one_eq_one hb', ZMod.pow_card, mul_one, sub_self]

end TauCeti.Int
