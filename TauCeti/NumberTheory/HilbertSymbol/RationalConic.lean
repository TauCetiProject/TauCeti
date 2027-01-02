/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.HilbertSymbol.Conic
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.OfSquarefree
import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.SumTwoSquares

/-!
# Conics with integer coefficients at a prime

Let `m` and `n` be integers such that the conic `m x² + n y² = 1` has a rational point
(`TauCeti.conicSymbol ℚ m n = 1`). Then the Hilbert symbol `(m, n)` over `ℚ_p` is `1` for every
prime `p`, and the explicit formulas for that symbol turn this into congruence conditions at the
primes that divide `m` exactly once, and at `2` when `m` and `n` are both odd. For `m = n` the conic
says that `m` is a sum of two rational squares.

In the other direction, the conic has a point over `ℚ_p` at every odd prime `p` that divides neither
`m` nor `n`, and at `p = 2` if `m` and `n` are `1` modulo `4`. The two conditions are stated
together with `TauCeti.Multiquadratic.fundamentalDiscriminant`.

## Main results

* `TauCeti.legendreSym_eq_one_of_conicSymbol_eq_one`: `n` is a square modulo every odd prime that
  divides `m` exactly once and does not divide `n`.
* `TauCeti.emod_eight_eq_one_of_conicSymbol_eq_one`: if `m ≡ 2 mod 4` and `n ≡ 1 mod 4`,
  then `n ≡ 1 mod 8`.
* `TauCeti.emod_four_eq_one_or_emod_four_eq_one_of_conicSymbol_eq_one`: for odd `m` and `n`, one of
  them is `1` modulo `4`.
* `TauCeti.mod_four_eq_one_of_odd_padicValRat_of_conicSymbol_self_eq_one`: if `m = n`, the odd
  primes at which `m` has odd valuation are `1` modulo `4`.
* `TauCeti.emod_four_eq_one_of_conicSymbol_self_eq_one`: if `m = n` is odd, it is `1` modulo `4`.
* `TauCeti.conicSymbol_padic_eq_one_of_not_dvd_fundamentalDiscriminant`: the conic has a point over
  `ℚ_p` if `p` divides neither `fundamentalDiscriminant m` nor `fundamentalDiscriminant n`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1, Theorem 1.
-/

public section

open TauCeti.Multiquadratic

namespace TauCeti

/-- A rational point of a conic with integer coefficients makes the Hilbert symbol of the
coefficients over `ℚ_p` equal to `1`. -/
private theorem hilbertSymbol_eq_one_of_conicSymbol_eq_one {p : ℕ} [Fact p.Prime] {m n : ℤ}
    (h : conicSymbol ℚ (m : ℚ) n = 1) {u v : ℚ_[p]ˣ} (hu : (u : ℚ_[p]) = m)
    (hv : (v : ℚ_[p]) = n) : hilbertSymbol u v = 1 := by
  rw [← conicSymbol_eq_hilbertSymbol two_ne_zero, hu, hv]
  simpa using conicSymbol_map_eq_one (Rat.castHom ℚ_[p]) h

/-- **The local condition at an odd prime.** If the conic `m x² + n y² = 1` has a rational point
and the odd prime `p` divides `m` exactly once and does not divide `n`, then `n` is a square modulo
`p`. -/
theorem legendreSym_eq_one_of_conicSymbol_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m n : ℤ}
    (hpm : (p : ℤ) ∣ m) (hpm2 : ¬(p : ℤ) ^ 2 ∣ m) (hpn : ¬(p : ℤ) ∣ n)
    (h : conicSymbol ℚ (m : ℚ) n = 1) : legendreSym p n = 1 := by
  obtain ⟨k, rfl⟩ := hpm
  have hpk : ¬(p : ℤ) ∣ k := fun hk ↦ hpm2 (by rw [sq]; exact mul_dvd_mul_left _ hk)
  have key := Padic.coe_hilbertSymbol_pow_mul_intCast_pow_mul_intCast hp 1 0 hpk hpn
  rw [hilbertSymbol_eq_one_of_conicSymbol_eq_one h (by simp) (by simp)] at key
  simpa using key.symm

/-- **The local condition at `2`.** If the conic `m x² + n y² = 1` has a rational point,
`m ≡ 2 mod 4` and `n ≡ 1 mod 4`, then `n ≡ 1 mod 8`. -/
theorem emod_eight_eq_one_of_conicSymbol_eq_one {m n : ℤ} (hm : m % 4 = 2) (hn : n % 4 = 1)
    (h : conicSymbol ℚ (m : ℚ) n = 1) : n % 8 = 1 := by
  obtain ⟨k, rfl⟩ : 2 ∣ m := by omega
  have hk : Odd k := Int.odd_iff.mpr (by omega)
  have hn' : Odd n := Int.odd_iff.mpr (by omega)
  have hk0 : ((2 * k : ℤ) : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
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

/-- **The local condition at `2` for odd coefficients.** If `m` and `n` are odd and the conic
`m x² + n y² = 1` has a rational point, then `m ≡ 1 mod 4` or `n ≡ 1 mod 4`. -/
theorem emod_four_eq_one_or_emod_four_eq_one_of_conicSymbol_eq_one {m n : ℤ} (hm : Odd m)
    (hn : Odd n) (h : conicSymbol ℚ (m : ℚ) n = 1) : m % 4 = 1 ∨ n % 4 = 1 := by
  have hm0 : (m : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; simp at hm)
  have hn0 : (n : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr (by rintro rfl; simp at hn)
  have key := hilbertSymbol_padicTwo_of_eq_two_zpow_mul_intCast (a := Units.mk0 _ hm0)
    (b := Units.mk0 _ hn0) (α := 0) (β := 0) hm hn (by simp) (by simp)
  rw [hilbertSymbol_eq_one_of_conicSymbol_eq_one h rfl rfl, eq_comm, neg_one_uzpow_eq_one_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at key
  have hdvd := Int.prime_two.dvd_mul.mp (by simpa using key)
  have := Int.odd_iff.mp hm
  have := Int.odd_iff.mp hn
  omega

/-- **Prime factors in the diagonal case.** If the conic `a x² + a y² = 1` has a rational point,
that is `a` is a nonzero sum of two rational squares, then every odd prime at which `a` has odd
valuation is `1` modulo `4`. -/
theorem mod_four_eq_one_of_odd_padicValRat_of_conicSymbol_self_eq_one {a : ℚ}
    (h : conicSymbol ℚ a a = 1) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpa : Odd (padicValRat p a)) :
    p % 4 = 1 := by
  by_contra h1
  have hp4 : p % 4 = 3 := by have := hp.eq_two_or_odd; omega
  obtain ⟨x, y, hxy⟩ := (conicSymbol_eq_one_iff _ _).mp h
  have hev := Rat.even_padicValRat_sq_add_sq (a * x) (a * y) hp hp4
  rw [show (a * x) ^ 2 + (a * y) ^ 2 = a by linear_combination a * hxy] at hev
  exact Int.not_even_iff_odd.mpr hpa hev

/-- **The residue modulo `4` in the diagonal case.** If `a` is an odd integer and the conic
`a x² + a y² = 1` has a rational point, that is `a` is a sum of two rational squares, then
`a ≡ 1 mod 4`. -/
theorem emod_four_eq_one_of_conicSymbol_self_eq_one {a : ℤ} (ha : Odd a)
    (h : conicSymbol ℚ (a : ℚ) a = 1) : a % 4 = 1 := by
  simpa using emod_four_eq_one_or_emod_four_eq_one_of_conicSymbol_eq_one ha ha h

/-- **Local solubility.** If the prime `p` divides neither `fundamentalDiscriminant a` nor
`fundamentalDiscriminant b`, then the conic `a x² + b y² = 1` has a point over `ℚ_p`. For odd `p`
the hypotheses say that `p` divides neither `a` nor `b`, and for `p = 2` that `a` and `b` are `1`
modulo `4`. For squarefree `a` and `b` they say that `p` ramifies in neither `ℚ(√a)` nor
`ℚ(√b)`. -/
theorem conicSymbol_padic_eq_one_of_not_dvd_fundamentalDiscriminant {a b : ℤ} {p : ℕ} [Fact p.Prime]
    (hpa : ¬(p : ℤ) ∣ fundamentalDiscriminant a) (hpb : ¬(p : ℤ) ∣ fundamentalDiscriminant b) :
    conicSymbol ℚ_[p] (a : ℚ_[p]) b = 1 := by
  have hpa' : ¬(p : ℤ) ∣ a := fun h ↦ hpa (h.trans (dvd_fundamentalDiscriminant a))
  have hpb' : ¬(p : ℤ) ∣ b := fun h ↦ hpb (h.trans (dvd_fundamentalDiscriminant b))
  have ha0 : (a : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hpa' (h ▸ dvd_zero _)
  have hb0 : (b : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr fun h ↦ hpb' (h ▸ dvd_zero _)
  have hconic := conicSymbol_eq_hilbertSymbol two_ne_zero (Units.mk0 _ ha0) (Units.mk0 _ hb0)
  rw [Units.val_mk0, Units.val_mk0] at hconic
  rw [hconic]
  rcases eq_or_ne p 2 with rfl | hp2
  · -- Both are `1` modulo `4`, so Serre's formula has an even exponent.
    have ha4 := (two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one a).mp hpa
    have hb4 := (two_not_dvd_fundamentalDiscriminant_iff_mod_four_eq_one b).mp hpb
    rw [hilbertSymbol_padicTwo_of_eq_two_zpow_mul_intCast (α := 0) (β := 0) (m := a) (n := b)
      (Int.odd_iff.mpr (by omega)) (Int.odd_iff.mpr (by omega)) (by simp) (by simp)]
    have hk : (a - 1) / 2 = 2 * ((a - 1) / 4) := by omega
    simp [hk, CharTwo.two_eq_zero (R := ZMod 2)]
  · exact Padic.hilbertSymbol_intCast_intCast_eq_one hp2 hpa' hpb'

end TauCeti
