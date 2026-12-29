/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.HilbertSymbol.Conic
import TauCeti.Data.Rat.SquarefreePart
import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo

/-!
# Congruence conditions for conics with a rational point

Let `m` and `n` be integers, `m` squarefree, such that the conic `m x² + n y² = 1` has a rational
point (`TauCeti.conicSymbol ℚ m n = 1`). Then the Hilbert symbol `(m, n)` over `ℚ_p` is `1` for
every prime `p`, and the explicit formulas for that symbol turn this into congruence conditions at
the prime factors of `m`.

## Main results

* `TauCeti.legendreSym_eq_one_of_conicSymbol_eq_one`: `n` is a square modulo every odd prime that
  divides `m` but not `n`.
* `TauCeti.emod_eight_eq_one_of_conicSymbol_eq_one`: if `m` is even and `n ≡ 1 mod 4`, then
  `n ≡ 1 mod 8`.
* `TauCeti.emod_four_eq_one_of_conicSymbol_self_eq_one`: if `m = n`, the odd prime factors of `m`
  are `1` modulo `4`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1, Theorem 1.
-/

public section

namespace TauCeti

/-- A rational point of a conic with integer coefficients makes the Hilbert symbol of the
coefficients over `ℚ_p` equal to `1`. -/
private theorem hilbertSymbol_eq_one_of_conicSymbol_eq_one {p : ℕ} [Fact p.Prime] {m n : ℤ}
    (h : conicSymbol ℚ (m : ℚ) n = 1) {u v : ℚ_[p]ˣ} (hu : (u : ℚ_[p]) = m)
    (hv : (v : ℚ_[p]) = n) : hilbertSymbol u v = 1 := by
  rw [← conicSymbol_eq_hilbertSymbol two_ne_zero, hu, hv]
  simpa using conicSymbol_map_eq_one (Rat.castHom ℚ_[p]) h

/-- **The local condition at an odd prime.** If the conic `m x² + n y² = 1` has a rational point,
`m` is squarefree and the odd prime `p` divides `m` but not `n`, then `n` is a square modulo `p`. -/
theorem legendreSym_eq_one_of_conicSymbol_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m n : ℤ}
    (hm : Squarefree m) (hpm : (p : ℤ) ∣ m) (hpn : ¬(p : ℤ) ∣ n)
    (h : conicSymbol ℚ (m : ℚ) n = 1) : legendreSym p n = 1 := by
  obtain ⟨k, rfl⟩ := hpm
  have hpk : ¬(p : ℤ) ∣ k := fun hk ↦ (Nat.prime_iff_prime_int.mp Fact.out).not_isUnit
    (hm _ (mul_dvd_mul_left _ hk))
  have key := Padic.coe_hilbertSymbol_pow_mul_intCast_pow_mul_intCast hp 1 0 hpk hpn
  rw [hilbertSymbol_eq_one_of_conicSymbol_eq_one h (by simp) (by simp)] at key
  simpa using key.symm

/-- **The local condition at `2`.** If the conic `m x² + n y² = 1` has a rational point, `m` is
squarefree and even, and `n ≡ 1 mod 4`, then `n ≡ 1 mod 8`. -/
theorem emod_eight_eq_one_of_conicSymbol_eq_one {m n : ℤ} (hm : Squarefree m) (h2 : 2 ∣ m)
    (hn : n % 4 = 1) (h : conicSymbol ℚ (m : ℚ) n = 1) : n % 8 = 1 := by
  obtain ⟨k, rfl⟩ := h2
  have hk : Odd k := by
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    exact fun hk ↦ Int.prime_two.not_isUnit (hm _ (mul_dvd_mul_left _ hk))
  have hn' : Odd n := Int.odd_iff.mpr (by omega)
  have hk0 : ((2 * k : ℤ) : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr hm.ne_zero
  have hn0 : (n : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have key := hilbertSymbol_padicTwo_of_eq_two_zpow_mul_intCast (a := Units.mk0 _ hk0)
    (b := Units.mk0 _ hn0) (α := 1) (β := 0) hk hn' (by simp) (by simp)
  rw [hilbertSymbol_eq_one_of_conicSymbol_eq_one h rfl rfl, eq_comm, neg_one_uzpow_eq_one_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at key
  obtain ⟨j, rfl⟩ : ∃ j, n = 4 * j + 1 := ⟨n / 4, by omega⟩
  have h1 : (4 * j + 1 - 1) / 2 = 2 * j := by omega
  have h2 : ((4 * j + 1) ^ 2 - 1) / 8 = 2 * j ^ 2 + j := by
    rw [show (4 * j + 1) ^ 2 - 1 = 8 * (2 * j ^ 2 + j) by ring]
    simp
  rw [h1, h2] at key
  have : (2 : ℤ) ∣ j := by
    obtain ⟨t, ht⟩ := key
    exact ⟨t - (k - 1) / 2 * j - j ^ 2, by push_cast at ht; linear_combination ht⟩
  omega

/-- **Prime factors in the diagonal case.** If `a` is squarefree and the conic `a x² + a y² = 1` has
a rational point, that is `a` is a sum of two rational squares, then every odd prime factor of `a`
is `1` modulo `4`. -/
theorem emod_four_eq_one_of_conicSymbol_self_eq_one {a : ℤ} (ha : Squarefree a)
    (h : conicSymbol ℚ (a : ℚ) a = 1) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpa : (p : ℤ) ∣ a) :
    p % 4 = 1 := by
  by_contra h1
  have hp4 : p % 4 = 3 := by have := hp.eq_two_or_odd; omega
  obtain ⟨x, y, hxy⟩ := (conicSymbol_eq_one_iff _ _).mp h
  have hev := Rat.even_padicValRat_sq_add_sq (a * x) (a * y) hp hp4
  rw [show ((a : ℚ) * x) ^ 2 + (a * y) ^ 2 = a by linear_combination (a : ℚ) * hxy] at hev
  have : Fact p.Prime := ⟨hp⟩
  exact Int.not_even_iff_odd.mpr
    ((Rat.odd_padicValRat_intCast_iff_dvd_of_squarefree ha).mpr hpa) hev

end TauCeti
