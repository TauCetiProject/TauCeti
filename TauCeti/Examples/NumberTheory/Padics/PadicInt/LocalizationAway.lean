/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Padics.PadicInt.LocalizationAway
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Checks for local detection of divisibility in `ℤ[1/Δ]`

These checks cover:

* the map `ℤ[1/3] → ℤ_2`, which sends `1/3`, `2/3` and `-1/9` to themselves in `ℚ_2`;
* localized divisibility with numerator zero: every local condition `d ∣ 0` holds;
* `Δ = -1`, which inverts nothing and keeps every prime condition: `d ∣ b` in `ℤ` exactly when
  `d ∣ b` in `ℤ_p` for every prime `p`;
* `Δ = 4 = 2²`, which removes exactly the condition at `2`: the primes tested are the primes
  `p ≠ 2`, and `2` divides `1` in `ℤ[1/4]`, as `2` is a unit of every tested `ℤ_p`;
* a denominator at an uninverted prime fails local integrality: `1/3 ∉ ℤ[1/2]`, detected in `ℤ_3`;
* the valuation form: `9 ∤ 2 ^ k * 3` for every `k`, as `v_3(9) = 2 > 1 = v_3(3)`.
-/

namespace TauCeti.Examples.LocalizationAway

open IsLocalization IsLocalization.Away

-- `ℤ[1/3] → ℤ_2 → ℚ_2` sends `1/3` to `1/3`.
example :
    (toPadicInt 2 (by decide : ¬((2 : ℕ) : ℤ) ∣ 3)
      (invSelf (3 : ℤ) : Localization.Away (3 : ℤ)) : ℚ_[2]) = 1 / 3 := by
  simp [invSelf]

-- It sends `2/3` to `2/3`.
example :
    (toPadicInt 2 (by decide : ¬((2 : ℕ) : ℤ) ∣ 3)
      (mk' (Localization.Away (3 : ℤ)) (2 : ℤ) ⟨3, Submonoid.mem_powers 3⟩) : ℚ_[2]) =
      2 / 3 := by
  simp

-- It sends `-1/9` to `-1/9`.
example :
    (toPadicInt 2 (by decide : ¬((2 : ℕ) : ℤ) ∣ 3)
      (mk' (Localization.Away (3 : ℤ)) (-1 : ℤ) ⟨9, (Submonoid.mem_powers_iff 9 3).2 ⟨2, rfl⟩⟩) :
        ℚ_[2]) = -1 / 9 := by
  simp

-- Localized divisibility admits numerator zero: `d ∣ Δ ^ 0 * 0`, so every local condition holds.
example (Δ d : ℤ) : ∀ (p : ℕ) [Fact p.Prime], ¬(p : ℤ) ∣ Δ → (d : ℤ_[p]) ∣ ((0 : ℤ) : ℤ_[p]) :=
  Int.exists_dvd_pow_mul_iff_forall_dvd_padicInt.1 ⟨0, by simp⟩

-- For `Δ = -1` every prime is tested: `d ∣ b` in `ℤ` exactly when `d ∣ b` in every `ℤ_p`.
example (d b : ℤ) : d ∣ b ↔ ∀ (p : ℕ) [Fact p.Prime], (d : ℤ_[p]) ∣ (b : ℤ_[p]) := by
  have hunit (p : ℕ) [hp : Fact p.Prime] : ¬(p : ℤ) ∣ -1 := fun h ↦
    hp.out.not_dvd_one (by simpa using Int.natCast_dvd.1 h)
  constructor
  · exact fun h p _ ↦ Int.exists_dvd_pow_mul_iff_forall_dvd_padicInt.1 ⟨0, by simpa using h⟩ p
      (hunit p)
  · intro h
    obtain ⟨k, hk⟩ := (Int.exists_dvd_pow_mul_iff_forall_dvd_padicInt (Δ := -1)).2
      fun p _ _ ↦ h p
    exact (((isUnit_one.neg).pow k).dvd_mul_left).1 hk

-- For `Δ = 4 = 2²` the primes tested are exactly the primes `p ≠ 2`.
example (p : ℕ) (hp : p.Prime) : ¬(p : ℤ) ∣ 4 ↔ p ≠ 2 := by
  rw [Ne, not_iff_not, show (4 : ℤ) = ((2 ^ 2 : ℕ) : ℤ) by norm_num, Int.natCast_dvd_natCast]
  exact ⟨fun h ↦ (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h),
    fun h ↦ by rw [h]; norm_num⟩

-- So `2` divides `1` in `ℤ[1/4]`: it is a unit of `ℤ_p` for every tested prime `p`.
example : (2 : Localization.Away (4 : ℤ)) ∣ 1 := by
  rw [dvd_iff_forall_toPadicInt_dvd 4]
  intro p _ hp
  rw [map_ofNat, map_one, ← isUnit_iff_dvd_one]
  exact_mod_cast PadicInt.isUnit_intCast_iff.2 fun h ↦ hp (h.trans (by norm_num))

-- A denominator at an uninverted prime fails local integrality: `1/3 ∉ ℤ[1/2]`, as `3` does not
-- divide `1` in `ℤ_3`.
example : ¬(3 : Localization.Away (2 : ℤ)) ∣ 1 := by
  rw [dvd_iff_forall_toPadicInt_dvd 2]
  intro h
  have h3 := h 3 (by decide)
  rw [map_ofNat, map_one, ← isUnit_iff_dvd_one] at h3
  exact (PadicInt.isUnit_natCast_iff (p := 3) (n := 3)).1 (by exact_mod_cast h3) dvd_rfl

-- The valuation form: `9 ∤ 2 ^ k * 3` for every `k`, as `v_3(9) = 2 > 1 = v_3(3)`.
example : ¬∃ k : ℕ, (9 : ℤ) ∣ 2 ^ k * 3 := by
  rw [Int.exists_dvd_pow_mul_iff_forall_padicValInt_le (by norm_num) (by norm_num)]
  intro h
  have h3 := h 3 Nat.prime_three (by decide)
  have h9 : 2 ≤ padicValInt 3 9 :=
    ((padicValInt_dvd_iff (p := 3) 2 9).1 (by norm_num)).resolve_left (by norm_num)
  have h33 : padicValInt 3 3 = 1 := by simpa using padicValInt.self (p := 3) (by norm_num)
  omega

end TauCeti.Examples.LocalizationAway
