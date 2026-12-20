/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.IntervalCases

/-!
# Parity facts for integers

For an odd integer `c`, `24 ∣ c (c² - 1)`: the factor `c² - 1` is divisible by `8`
(`Int.eight_dvd_sq_sub_one_of_odd`), and the product `(c - 1) c (c + 1)` of three consecutive
integers is divisible by `3`. The proof checks every residue class modulo `24`. For `c` prime to
`6` the factor `c` can be cancelled, so `24 ∣ c² - 1`; this is the congruence that makes the
`c`-smoothing `c²[g] - [g_c]` of Siegel units kill twelfth roots of unity, and its form for
natural numbers, `ℓ ^ 2 ≡ 1 [MOD 24]`, fixes the exponent of the eta quotient `η(ℓ² τ) / η(τ)`.
Modulo eight, the square of an odd integer or natural number is `1`.
An odd integer is also nonzero, hence either negative or positive.

## Main results

* `Int.twentyFour_dvd_mul_sq_sub_one_of_odd`: for odd `c`, `24 ∣ c (c² - 1)`.
* `Int.twentyFour_dvd_sq_sub_one_of_isCoprime`: for `c` prime to `6`, `24 ∣ c² - 1`.
* `Nat.sq_modEq_one_of_coprime_six`: for `ℓ` prime to `6`, `ℓ ^ 2 ≡ 1 [MOD 24]`.
* `ZMod.intCast_sq_eq_one_of_odd`, `ZMod.natCast_sq_eq_one_of_odd`: an odd square is `1` in
  `ZMod 8`.
* `Int.lt_or_gt_of_odd`: an odd integer is negative or positive.
-/

public section

namespace Int

/-- For odd `c`, `24 ∣ c (c² - 1)`. -/
theorem twentyFour_dvd_mul_sq_sub_one_of_odd {c : ℤ} (hc : Odd c) : 24 ∣ c * (c ^ 2 - 1) := by
  obtain ⟨u, rfl⟩ := hc
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp
  push_cast
  generalize (u : ZMod 24) = U
  revert U
  decide

/-- For `c` prime to `6`, `24 ∣ c² - 1`. -/
theorem twentyFour_dvd_sq_sub_one_of_isCoprime {c : ℤ} (hc : IsCoprime c 6) :
    24 ∣ c ^ 2 - 1 := by
  have h₂ : ¬ 2 ∣ c := fun h ↦ by
    simpa [Int.isUnit_iff] using hc.isUnit_of_dvd' h (by norm_num)
  have h₃ : ¬ 3 ∣ c := fun h ↦ by
    simpa [Int.isUnit_iff] using hc.isUnit_of_dvd' h (by norm_num)
  rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, sq, Int.mul_emod]
  have h₀ : 0 ≤ c % 24 := Int.emod_nonneg c (by norm_num)
  have h₂₄ : c % 24 < 24 := Int.emod_lt_of_pos c (by norm_num)
  interval_cases h : c % 24 <;> omega

end Int

namespace ZMod

/-- The square of an odd integer is `1` modulo eight. -/
theorem intCast_sq_eq_one_of_odd {c : ℤ} (hc : Odd c) : (c : ZMod 8) ^ 2 = 1 := by
  obtain ⟨u, rfl⟩ := hc
  push_cast
  generalize (u : ZMod 8) = U
  revert U
  decide

/-- The square of an odd natural number is `1` modulo eight. -/
theorem natCast_sq_eq_one_of_odd {n : ℕ} (hn : Odd n) : (n : ZMod 8) ^ 2 = 1 := by
  exact_mod_cast intCast_sq_eq_one_of_odd (by exact_mod_cast hn : Odd (n : ℤ))

end ZMod

namespace Int

/-- An odd integer is negative or positive. -/
theorem lt_or_gt_of_odd {d : ℤ} (hd : Odd d) : d < 0 ∨ 0 < d :=
  lt_or_gt_of_ne (by rintro rfl; simp at hd)

end Int

/-- The square of a natural number prime to `6` is `1` modulo `24`. -/
theorem Nat.sq_modEq_one_of_coprime_six {ℓ : ℕ} (hℓ : ℓ.Coprime 6) : ℓ ^ 2 ≡ 1 [MOD 24] := by
  have := Int.twentyFour_dvd_sq_sub_one_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hℓ)
  exact (Nat.modEq_iff_dvd.mpr (by exact_mod_cast this)).symm
