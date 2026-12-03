/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Carmichael

/-!
# Divisibility characterizations of the Carmichael function

For `n ≠ 0`, the Carmichael function `ArithmeticFunction.carmichael n` is the exponent of the
unit group `(ZMod n)ˣ`. This file exposes the resulting divisibility characterizations over
`(ZMod n)ˣ` and over coprime elements of `ZMod n`.

## Main results

* `ArithmeticFunction.carmichael_dvd_iff`: for `n ≠ 0`, `carmichael n ∣ d` if and only if
  `a ^ d = 1` for every `a : (ZMod n)ˣ`.
* `ArithmeticFunction.carmichael_dvd_iff_forall_coprime_pow_eq_one`: for `[NeZero n]`,
  `carmichael n ∣ d` if and only if `a ^ d = 1` for every `a : ZMod n` with `a.val.Coprime n`.
-/

public section

namespace ArithmeticFunction

/-- For `n ≠ 0`, `carmichael n` divides `d` if and only if every unit of `ZMod n` satisfies
`a ^ d = 1`. -/
theorem carmichael_dvd_iff {n d : ℕ} (hn : n ≠ 0) :
    carmichael n ∣ d ↔ ∀ a : (ZMod n)ˣ, a ^ d = 1 := by
  rw [carmichael_eq_exponent hn, Monoid.exponent_dvd_iff_forall_pow_eq_one]

/-- For `[NeZero n]`, `carmichael n` divides `d` if and only if every `a : ZMod n` with
`a.val.Coprime n` satisfies `a ^ d = 1`. -/
theorem carmichael_dvd_iff_forall_coprime_pow_eq_one {n d : ℕ} [NeZero n] :
    carmichael n ∣ d ↔ ∀ a : ZMod n, a.val.Coprime n → a ^ d = 1 := by
  rw [carmichael_dvd_iff (NeZero.ne n)]
  refine ⟨fun h a ha ↦ ?_, fun h x ↦ Units.ext ?_⟩
  · simpa using congrArg Units.val (h (ZMod.unitOfCoprime a.val ha))
  · simpa using h x (ZMod.val_coe_unit_coprime x)

end ArithmeticFunction
