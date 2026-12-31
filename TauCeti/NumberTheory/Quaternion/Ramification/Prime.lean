/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import TauCeti.NumberTheory.Padics.SerreSigns
public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Ramification of a rational quaternion algebra at a prime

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

The file also gives forms of these criteria that do not need integer data. At an odd prime `p`,
the ramification of `ℍ[ℚ,c,b]` with `c` an integer prime to `p` and `b ∈ ℚˣ` arbitrary depends
only on the parity of `v_p(b)` and on `c` modulo `p`; for `c = -1, 2, -2` it depends only on the
parity of `v_p(b)` and on `p` modulo `8`. At `2`, Serre's formula is restated for `a = 2 ^ α u` and
`b = 2 ^ β v` with `u` and `v` units of `ℤ_2`, and from it follow criteria for `b` in the
congruence classes `3 + 4 ℤ_(2)` and `5 + 8 ℤ_(2)`. These are the facts that the prime-class
semilocal rings of `TauCeti.NumberTheory.Dioph.Rat.PrimeClass` use.

## Main results

* `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_iff_of_ne_two`: ramification at an odd prime in
  Legendre symbols.
* `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_iff_odd_padicValRat_of_ne_two`: at an odd prime
  `p`, `ℍ[ℚ,c,b]` with `c` an integer prime to `p` ramifies exactly when `v_p(b)` is odd and `c` is
  not a square modulo `p`.
* `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_neg_one_left_iff_of_ne_two`,
  `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_two_left_iff_of_ne_two`,
  `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_neg_two_left_iff_of_ne_two`: at an odd prime `p`,
  `ℍ[ℚ,c,b]` for `c = -1, 2, -2` ramifies exactly when `v_p(b)` is odd and `p` lies in the
  appropriate two classes modulo `8`.
* `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_two_iff`: ramification at `2` by Serre's signs.
* `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_two_iff_of_eq_two_zpow_mul`: ramification at `2` by
  Serre's signs of `2`-adic units, for arbitrary `a, b ∈ ℚˣ`.
* `TauCeti.QuaternionAlgebra.isRamifiedAtPrime_two_neg_left_iff_of_eq_three_add_four_mul`: for
  `b ∈ 3 + 4 ℤ_(2)`, exactly one of `ℍ[ℚ,-a,b]` and `ℍ[ℚ,a,b]` ramifies at `2`.
* `TauCeti.QuaternionAlgebra.not_isRamifiedAtPrime_two_neg_one_neg_of_eq_three_add_four_mul`,
  `TauCeti.QuaternionAlgebra.not_isRamifiedAtPrime_two_neg_two_neg_of_eq_five_add_eight_mul`:
  `ℍ[ℚ,-1,-b]` is unramified at `2` for `b ∈ 3 + 4 ℤ_(2)`, and so is `ℍ[ℚ,-2,-b]` for
  `b ∈ 5 + 8 ℤ_(2)`.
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

section OddPrime

variable {ℓ : ℕ} [Fact ℓ.Prime]

private theorem not_dvd_of_natAbs_le_two (hℓ : ℓ ≠ 2) {c : ℤ} (hc0 : c ≠ 0) (hc : c.natAbs ≤ 2) :
    ¬(ℓ : ℤ) ∣ c := by
  intro h
  have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 hc0) (Int.natCast_dvd.1 h)
  have h2 := (Fact.out : ℓ.Prime).two_le
  omega

/-- At an odd prime `ℓ`, `ℍ[ℚ,-1,b]` ramifies exactly when `v_ℓ(b)` is odd and `ℓ ≡ 3, 7
(mod 8)`. -/
theorem isRamifiedAtPrime_neg_one_left_iff_of_ne_two (hℓ : ℓ ≠ 2) (b : ℚˣ) :
    IsRamifiedAtPrime (-1) b ℓ ↔ Odd (padicValRat ℓ b) ∧ (ℓ % 8 = 3 ∨ ℓ % 8 = 7) := by
  rw [isRamifiedAtPrime_iff_odd_padicValRat_of_ne_two hℓ (c := -1)
    (not_dvd_of_natAbs_le_two hℓ (by norm_num) (by norm_num)) (by simp),
    legendreSym.at_neg_one hℓ, ZMod.χ₄_nat_eq_if_mod_four]
  have := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).2 hℓ
  split_ifs <;> simp <;> omega

/-- At an odd prime `ℓ`, `ℍ[ℚ,2,b]` ramifies exactly when `v_ℓ(b)` is odd and `ℓ ≡ 3, 5
(mod 8)`. -/
theorem isRamifiedAtPrime_two_left_iff_of_ne_two (hℓ : ℓ ≠ 2) (b : ℚˣ) :
    IsRamifiedAtPrime (Units.mk0 2 two_ne_zero) b ℓ ↔
      Odd (padicValRat ℓ b) ∧ (ℓ % 8 = 3 ∨ ℓ % 8 = 5) := by
  rw [isRamifiedAtPrime_iff_odd_padicValRat_of_ne_two hℓ (c := 2)
    (not_dvd_of_natAbs_le_two hℓ (by norm_num) (by norm_num)) (by simp),
    legendreSym.at_two hℓ, ZMod.χ₈_nat_eq_if_mod_eight]
  have := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).2 hℓ
  split_ifs <;> simp <;> omega

/-- At an odd prime `ℓ`, `ℍ[ℚ,-2,b]` ramifies exactly when `v_ℓ(b)` is odd and `ℓ ≡ 5, 7
(mod 8)`. -/
theorem isRamifiedAtPrime_neg_two_left_iff_of_ne_two (hℓ : ℓ ≠ 2) (b : ℚˣ) :
    IsRamifiedAtPrime (Units.mk0 (-2) (by norm_num)) b ℓ ↔
      Odd (padicValRat ℓ b) ∧ (ℓ % 8 = 5 ∨ ℓ % 8 = 7) := by
  rw [isRamifiedAtPrime_iff_odd_padicValRat_of_ne_two hℓ (c := -2)
    (not_dvd_of_natAbs_le_two hℓ (by norm_num) (by norm_num)) (by simp),
    legendreSym.at_neg_two hℓ, ZMod.χ₈'_nat_eq_if_mod_eight]
  have := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).2 hℓ
  split_ifs <;> simp <;> omega

end OddPrime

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

/-- **Ramification at `2`, from `2`-adic units.** If `a = 2 ^ α u` and `b = 2 ^ β v` in `ℚ_2`
with units `u, v` of `ℤ_2`, then `ℍ[ℚ,a,b]` is ramified at `2` exactly when
`ε(u) ε(v) + α ω(v) + β ω(u) = 1` in `ZMod 2`. -/
theorem isRamifiedAtPrime_two_iff_of_eq_two_zpow_mul {α β : ℤ} {u v : ℤ_[2]ˣ}
    (ha : ((a : ℚ) : ℚ_[2]) = 2 ^ α * u) (hb : ((b : ℚ) : ℚ_[2]) = 2 ^ β * v) :
    IsRamifiedAtPrime a b 2 ↔
      serreEps u * serreEps v + (α : ZMod 2) * serreOmega v + (β : ZMod 2) * serreOmega u = 1 := by
  rw [isRamifiedAtPrime_def, hilbertSymbol_padicTwo (α := α) (β := β) (u := u) (v := v)
    (by simpa using ha) (by simpa using hb)]
  generalize serreEps u * serreEps v + (α : ZMod 2) * serreOmega v + (β : ZMod 2) * serreOmega u = x
  rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x with rfl | rfl <;> simp

/-- `(-1, b) = -1` over `ℚ_2` for `b ∈ 3 + 4 ℤ_(2)`. -/
private theorem hilbertSymbol_neg_one_map_eq_neg_one
    (hb : ∃ z : ℤ_[2], ((b : ℚ) : ℚ_[2]) = 3 + 4 * z) :
    hilbertSymbol (-1) (Units.map (algebraMap ℚ ℚ_[2] : ℚ →* ℚ_[2]) b) = -1 := by
  obtain ⟨z, hz⟩ := hb
  refine hilbertSymbol_neg_one_padicTwo_of_eq_neg_one_add_four_mul (w := z + 1) ?_
  trans -1 + 4 * ((z : ℚ_[2]) + 1)
  · simp [hz]
    ring
  · norm_cast

/-- For `b ∈ 3 + 4 ℤ_(2)`, exactly one of `ℍ[ℚ,-a,b]` and `ℍ[ℚ,a,b]` ramifies at `2`: their Hilbert
symbols over `ℚ_2` differ by the factor `(-1, b) = -1`. -/
theorem isRamifiedAtPrime_two_neg_left_iff_of_eq_three_add_four_mul (a : ℚˣ)
    (hb : ∃ z : ℤ_[2], ((b : ℚ) : ℚ_[2]) = 3 + 4 * z) :
    IsRamifiedAtPrime (-a) b 2 ↔ ¬IsRamifiedAtPrime a b 2 := by
  rw [isRamifiedAtPrime_def, isRamifiedAtPrime_def, ← neg_one_mul a, map_mul,
    hilbertSymbol_mul_left two_ne_zero, RingHom.toMonoidHom_eq_coe, Units.map_neg_one,
    hilbertSymbol_neg_one_map_eq_neg_one hb]
  rcases Int.units_eq_one_or (hilbertSymbol (Units.map (algebraMap ℚ ℚ_[2] : ℚ →* ℚ_[2]) a)
    (Units.map (algebraMap ℚ ℚ_[2] : ℚ →* ℚ_[2]) b)) with h | h <;>
    rw [h] <;> decide

/-- If `b ∈ 3 + 4 ℤ_(2)`, then `ℍ[ℚ,-1,-b]` is unramified at `2`. In particular this holds for
`b ∈ 3 + 8 ℤ_(2)` and for `b ∈ 7 + 8 ℤ_(2)`. -/
theorem not_isRamifiedAtPrime_two_neg_one_neg_of_eq_three_add_four_mul
    (hb : ∃ z : ℤ_[2], ((b : ℚ) : ℚ_[2]) = 3 + 4 * z) : ¬IsRamifiedAtPrime (-1) (-b) 2 := by
  rw [isRamifiedAtPrime_def, ← neg_one_mul b, map_mul, RingHom.toMonoidHom_eq_coe,
    Units.map_neg_one, hilbertSymbol_mul_right two_ne_zero,
    hilbertSymbol_neg_one_neg_one_padicTwo, hilbertSymbol_neg_one_map_eq_neg_one hb]
  decide

/-- If `b ∈ 5 + 8 ℤ_(2)`, then `ℍ[ℚ,-2,-b]` is unramified at `2`. -/
theorem not_isRamifiedAtPrime_two_neg_two_neg_of_eq_five_add_eight_mul
    (hb : ∃ z : ℤ_[2], ((b : ℚ) : ℚ_[2]) = 5 + 8 * z) :
    ¬IsRamifiedAtPrime (Units.mk0 (-2) (by norm_num)) (-b) 2 := by
  obtain ⟨z, hz⟩ := hb
  obtain ⟨u, hu, hres⟩ := PadicInt.exists_units_eq_of_eq_add_eight_mul (k := -5) (by decide)
    (x := ((-b : ℚˣ) : ℚ)) ⟨-z, by simp [hz]; ring⟩
  rw [isRamifiedAtPrime_two_iff_of_eq_two_zpow_mul (α := 1) (β := 0) (u := -1) (v := u)
    (by simp) (by simpa using hu), (serreEps_eq_one_iff u).2 (by rw [hres]; decide),
    (serreOmega_eq_one_iff u).2 (by rw [hres]; decide), serreEps_neg_one]
  simp only [mul_one, Int.cast_one, Int.cast_zero, zero_mul, add_zero]
  decide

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
