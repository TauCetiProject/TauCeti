/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.ZMod.Basic
import TauCeti.RingTheory.AdicCompletion.FactorialPower

/-!
# Checks for the factorial idempotent

A finite ring is complete for the zero ideal, with finite quotients, so its factorial idempotents
are the eventual values of the factorial powers. In `ZMod 6 ≃ ZMod 2 × ZMod 3`, multiplication by
`2` is nilpotent on the first factor and invertible on the second, and its factorial idempotent
is `4`, the idempotent cutting out the second factor. It is neither `0` nor `1`, so the factorial
idempotent of a non-unit need not vanish. The nilpotent `2` of `ZMod 8` has factorial idempotent
`0`, and the unit `3` of `ZMod 8` has factorial idempotent `1`.

Skinner and Wiles' exponents `p ^ n * (p ^ m - 1)` separate the unit and the nilpotent factors in
the same way. In `ZMod 25`, with `p = 5` and `m = 1`, the powers `2 ^ (5 ^ n * 4)` are eventually
`1`, the first of them being `2 ^ 20 = 1`; in `ZMod 125` the powers `5 ^ (5 ^ n * 4)` are
eventually `0`, as is already `5 ^ 3`. For `m = 0` all exponents vanish, and the powers of the
nilpotent `5` are constantly `1` rather than its factorial idempotent `0`.
-/

namespace TauCeti.FactorialIdempotentChecks

open scoped Nat

/-- In `ZMod 6`, the factorial idempotent of `2` is `4`. -/
example : (⊥ : Ideal (ZMod 6)).factorialIdempotent (2 : ZMod 6) = 4 := by
  refine Ideal.factorialIdempotent_eq_of_eventually_sub_mem fun _ ↦
    (Filter.eventually_ge_atTop 2).mono fun n hn ↦ ?_
  -- `n !` is even and positive, and `2 ^ 2 = 4` is idempotent.
  obtain ⟨m, hm⟩ := Nat.dvd_factorial two_pos hn
  have hm0 : m ≠ 0 := by rintro rfl; simp [Nat.factorial_ne_zero] at hm
  have h4 : IsIdempotentElem (4 : ZMod 6) := isIdempotentElem_iff.mpr (by decide)
  rw [hm, pow_mul, show (2 : ZMod 6) ^ 2 = 4 by decide, h4.pow_eq hm0, sub_self]
  exact Submodule.zero_mem _

/-- In `ZMod 8`, the nilpotent `2` has factorial idempotent `0`. -/
example : (⊥ : Ideal (ZMod 8)).factorialIdempotent (2 : ZMod 8) = 0 :=
  Ideal.factorialIdempotent_eq_zero_of_isNilpotent ⟨3, by decide⟩

/-- In `ZMod 8`, the unit `3` has factorial idempotent `1`. -/
example : (⊥ : Ideal (ZMod 8)).factorialIdempotent (3 : ZMod 8) = 1 :=
  Ideal.factorialIdempotent_eq_one_of_isUnit (isUnit_iff_exists_inv.mpr ⟨3, by decide⟩)

/-- In `ZMod 25`, the powers `2 ^ (5 ^ n * 4)` are eventually `1`. -/
example : ∀ᶠ n in Filter.atTop, (2 : ZMod 25) ^ (5 ^ n * (5 - 1)) = 1 := by
  have hpI (k : ℕ) : ∃ j, ((5 : ℕ) : ZMod 25) ^ j ∈ (⊥ : Ideal (ZMod 25)) ^ k •
      (⊤ : Submodule (ZMod 25) (ZMod 25)) :=
    ⟨2, by rw [show ((5 : ℕ) : ZMod 25) ^ 2 = 0 by decide]; exact Submodule.zero_mem _⟩
  have htI (k : ℕ) : ∃ j, ((2 : ZMod 25) ^ 5 - 2) ^ j ∈ (⊥ : Ideal (ZMod 25)) ^ k •
      (⊤ : Submodule (ZMod 25) (ZMod 25)) :=
    ⟨2, by rw [show ((2 : ZMod 25) ^ 5 - 2) ^ 2 = 0 by decide]; exact Submodule.zero_mem _⟩
  filter_upwards [Ideal.eventually_pow_pow_mul_sub_one_sub_factorialIdempotent_mem
    (by norm_num) (by norm_num) hpI htI 1] with n hn
  rwa [Ideal.factorialIdempotent_eq_one_of_isUnit (isUnit_iff_exists_inv.mpr ⟨13, by decide⟩),
    pow_one, Submodule.bot_smul, Submodule.mem_bot, sub_eq_zero] at hn

/-- The term `n = 1` of Skinner and Wiles' sequence in `ZMod 25`. -/
example : (2 : ZMod 25) ^ (5 ^ 1 * (5 - 1)) = 1 := by decide

/-- In `ZMod 125`, the powers `5 ^ (5 ^ n * 4)` are eventually `0`. -/
example : ∀ᶠ n in Filter.atTop, (5 : ZMod 125) ^ (5 ^ n * (5 - 1)) = 0 := by
  have hpI (k : ℕ) : ∃ j, ((5 : ℕ) : ZMod 125) ^ j ∈ (⊥ : Ideal (ZMod 125)) ^ k •
      (⊤ : Submodule (ZMod 125) (ZMod 125)) :=
    ⟨3, by rw [show ((5 : ℕ) : ZMod 125) ^ 3 = 0 by decide]; exact Submodule.zero_mem _⟩
  have htI (k : ℕ) : ∃ j, ((5 : ZMod 125) ^ 5 - 5) ^ j ∈ (⊥ : Ideal (ZMod 125)) ^ k •
      (⊤ : Submodule (ZMod 125) (ZMod 125)) :=
    ⟨3, by rw [show ((5 : ZMod 125) ^ 5 - 5) ^ 3 = 0 by decide]; exact Submodule.zero_mem _⟩
  filter_upwards [Ideal.eventually_pow_pow_mul_sub_one_sub_factorialIdempotent_mem
    (by norm_num) (by norm_num) hpI htI 1] with n hn
  rwa [Ideal.factorialIdempotent_eq_zero_of_isNilpotent ⟨3, by decide⟩, pow_one,
    Submodule.bot_smul, Submodule.mem_bot, sub_zero] at hn

/-- For `m = 0` the exponents `5 ^ n * (5 ^ 0 - 1)` vanish, so the powers of the nilpotent `5` in
`ZMod 125` are `1`, not its factorial idempotent `0`. -/
example (n : ℕ) : (5 : ZMod 125) ^ (5 ^ n * (5 ^ 0 - 1)) = 1 := by simp

end TauCeti.FactorialIdempotentChecks
