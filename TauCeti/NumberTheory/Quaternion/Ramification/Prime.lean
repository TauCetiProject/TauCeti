/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Ramification of a rational quaternion algebra at a prime, from integer data

The quaternion algebra `ℍ[ℚ,a,b]` is ramified at a prime `p` when the Hilbert symbol `(a, b)` over
`ℚ_p` is `-1` (`TauCeti.QuaternionAlgebra.IsRamifiedAtPrime`). Writing `a = p ^ α m` and
`b = p ^ β n` with integers `m` and `n` prime to `p`, Serre's closed formulas for the Hilbert
symbol over `ℚ_p` turn this into a finite computation with integers:

* for odd `p`, `ℍ[ℚ,a,b]` is ramified at `p` exactly when
  `(-1) ^ (α β (p - 1)/2) · (m / p) ^ β · (n / p) ^ α = -1`, in Legendre symbols;
* at `p = 2`, it is ramified exactly when
  `(m - 1)/2 · (n - 1)/2 + α (n² - 1)/8 + β (m² - 1)/8` is odd.

With the bound `TauCeti.QuaternionAlgebra.discNat_eq_of_forall_dvd_ramificationBound`, which only
asks about the primes dividing `2 · num(a) · den(a) · num(b) · den(b)`, this computes the
discriminant `D` of any explicit symbol algebra `ℍ[ℚ,a,b]` with integers `a` and `b`.

## Main results

* `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_iff_of_ne_two`: ramification at an odd prime in
  Legendre symbols.
* `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_iff_odd_padicValRat_of_ne_two`: at an odd prime
  `p`, `ℍ[ℚ,c,b]` with `c` an integer prime to `p` ramifies exactly when `v_p(b)` is odd and `c` is
  not a square modulo `p`.
* `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_two_iff`: ramification at `2` by Serre's signs.
* `TauCeti.QuaternionAlgebra.exists_pos_pos_isRamifiedAtPrime`: every rational prime ramifies in
  `ℍ[ℚ,a,b]` for some positive `a, b ∈ ℚˣ`.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter III, §1.2, Theorem 1.
-/

public section

namespace TauCeti.QuaternionAlgebra

variable {a b : ℚˣ}

/-- **Ramification at an odd prime.** For an odd prime `p`, if `a = p ^ α m` and `b = p ^ β n` with
integers `m` and `n` prime to `p`, then `ℍ[ℚ,a,b]` is ramified at `p` exactly when
`(-1) ^ (α β (p - 1)/2) · (m / p) ^ β · (n / p) ^ α = -1`. -/
theorem isRamifiedAtPrime_iff_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {α β : ℕ} {m n : ℤ}
    (hm : ¬(p : ℤ) ∣ m) (hn : ¬(p : ℤ) ∣ n) (ha : (a : ℚ) = p ^ α * m)
    (hb : (b : ℚ) = p ^ β * n) :
    IsRamifiedAtPrime a b p ↔
      (-1) ^ (α * β * ((p - 1) / 2)) * legendreSym p m ^ β * legendreSym p n ^ α = -1 := by
  rw [← Padic.coe_hilbertSymbol_pow_mul_intCast_pow_mul_intCast hp α β hm hn,
    isRamifiedAtPrime_def, Units.ext_iff, Units.val_neg, Units.val_one]
  congr! <;> ext <;> simp [ha, hb]

/-- **Ramification against an integer prime to an odd prime.** For an odd prime `p` and an integer
`c` prime to `p`, `ℍ[ℚ,c,b]` is ramified at `p` exactly when `v_p(b)` is odd and `c` is not a
square modulo `p`. -/
theorem isRamifiedAtPrime_iff_odd_padicValRat_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {c : ℤ} (hc : ¬(p : ℤ) ∣ c) (ha : (a : ℚ) = c) :
    IsRamifiedAtPrime a b p ↔ Odd (padicValRat p b) ∧ legendreSym p c = -1 := by
  obtain ⟨v, hv⟩ := Padic.exists_eq_zpow_valuation_mul (p := p) (x := ((b : ℚ) : ℚ_[p]))
    (by simp)
  have hcu := PadicInt.isUnit_intCast_iff.2 hc
  rw [isRamifiedAtPrime_def, Padic.hilbertSymbol_formula_of_ne_two hp (α := 0) (u := hcu.unit)
    (v := v) (by simp [ha]) (by simpa using hv)]
  -- Only the factor `(c / p) ^ v_p(b)` survives; it is a sign with value `legendreSym p c`.
  have hs : (((quadraticChar (ZMod p)).toUnitHom
      (Units.map (PadicInt.toZMod (p := p) : ℤ_[p] →* ZMod p) hcu.unit) : ℤˣ) : ℤ) =
      legendreSym p c := by
    simp [legendreSym]
  generalize (quadraticChar (ZMod p)).toUnitHom
      (Units.map (PadicInt.toZMod (p := p) : ℤ_[p] →* ZMod p) hcu.unit) = s at hs
  rw [← hs]
  simp only [zero_mul, zpow_zero, one_mul, mul_one]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · rcases Int.even_or_odd (padicValRat p b) with he | ho
    · simp [he.neg_one_zpow, Int.not_odd_iff_even.2 he]
    · simp [ho.neg_one_zpow, ho]

/-- **Ramification at `2`.** If `a = 2 ^ α m` and `b = 2 ^ β n` with odd integers `m` and `n`, then
`ℍ[ℚ,a,b]` is ramified at `2` exactly when `(m - 1)/2 · (n - 1)/2 + α (n² - 1)/8 + β (m² - 1)/8`
is odd. -/
theorem isRamifiedAtPrime_two_iff {α β m n : ℤ} (hm : Odd m) (hn : Odd n)
    (ha : (a : ℚ) = 2 ^ α * m) (hb : (b : ℚ) = 2 ^ β * n) :
    IsRamifiedAtPrime a b 2 ↔
      Odd ((m - 1) / 2 * ((n - 1) / 2) + α * ((n ^ 2 - 1) / 8) + β * ((m ^ 2 - 1) / 8)) := by
  rw [isRamifiedAtPrime_def, hilbertSymbol_padicTwo_of_eq_two_zpow_mul_intCast (α := α) (β := β)
    hm hn (by simp [ha]) (by simp [hb]), ← ZMod.intCast_eq_one_iff_odd]
  generalize ((_ : ℤ) : ZMod 2) = x
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl <;> simp

/-- Every rational prime `p` ramifies in `ℍ[ℚ,a,b]` for some positive `a, b ∈ ℚˣ`. -/
theorem exists_pos_pos_isRamifiedAtPrime (p : ℕ) [Fact p.Prime] :
    ∃ a b : ℚˣ, 0 < (a : ℚ) ∧ 0 < (b : ℚ) ∧ IsRamifiedAtPrime a b p := by
  rcases eq_or_ne p 2 with rfl | hp
  · refine ⟨Units.mk0 2 (by norm_num), Units.mk0 5 (by norm_num), by norm_num, by norm_num, ?_⟩
    rw [isRamifiedAtPrime_def]
    convert hilbertSymbol_two_five_padicTwo using 2 <;> ext <;> simp
  · have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    obtain ⟨r, hr⟩ := FiniteField.exists_nonsquare hchar
    have hr0 : r ≠ 0 := fun h0 ↦ hr (h0.symm ▸ IsSquare.zero)
    have hrv_pos : 0 < r.val := ZMod.val_pos.mpr hr0
    have hndvd_r : ¬(p : ℤ) ∣ (r.val : ℤ) := by
      rw [Int.natCast_dvd_natCast]; exact Nat.not_dvd_of_pos_of_lt hrv_pos (ZMod.val_lt r)
    let a : ℚˣ := Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    let b : ℚˣ := Units.mk0 (r.val : ℚ) (Nat.cast_ne_zero.mpr hrv_pos.ne')
    refine ⟨a, b, Nat.cast_pos.mpr (Fact.out : p.Prime).pos, Nat.cast_pos.mpr hrv_pos, ?_⟩
    rw [isRamifiedAtPrime_iff_of_ne_two hp (α := 1) (β := 0) (m := 1) (n := r.val)
      (by exact_mod_cast (Fact.out : p.Prime).not_dvd_one) hndvd_r (by simp [a]) (by simp [b])]
    have hleg : legendreSym p (r.val : ℤ) = -1 := by
      rw [legendreSym.eq_neg_one_iff]
      simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hr
    simp only [mul_zero, zero_mul, pow_zero, mul_one, pow_one, legendreSym.at_one, one_mul, hleg]

end TauCeti.QuaternionAlgebra
