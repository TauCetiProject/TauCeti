/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.IntUnitsPower
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.NumberTheory.Padics.DyadicUnits
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Serre's sign functions on `ℤ_2ˣ` and the square classes of `2`-adic units

For a unit `u` of `ℤ_2`, Serre (*A Course in Arithmetic*, Chapter I, §3.2) puts

* `ε(u) = (u − 1)/2 mod 2`, and
* `ω(u) = (u² − 1)/8 mod 2`.

Both depend only on `u mod 8`: on the odd residues `1, 3, 5, 7` they take the values
`ε = 0, 1, 0, 1` and `ω = 0, 1, 1, 0`. They are the `ZMod 2`-valued logarithms of the characters
`ZMod.χ₄` and `ZMod.χ₈` of Mathlib, and they are the exponents in Serre's closed formula for the
Hilbert symbol over `ℚ_2`.

The point of `ε` and `ω` is that together they classify `2`-adic units up to squares. A unit is
the square of a unit exactly when it is `1 mod 8`, and every unit `u` satisfies

`u = (-1) ^ ε(u) · 5 ^ ω(u) · w²`

for some unit `w`. Read in `ℚ_2`, a unit of `ℤ_2` is a square of `ℚ_2` exactly when it is
`1 mod 8`.

## Main definitions

* `TauCeti.serreEps`: Serre's `ε : ℤ_2ˣ → ZMod 2`.
* `TauCeti.serreOmega`: Serre's `ω : ℤ_2ˣ → ZMod 2`.

## Main results

* `TauCeti.serreEps_eq_one_iff`, `TauCeti.serreOmega_eq_one_iff` (and the `_eq_zero_iff`
  variants): the values of `ε` and `ω` in terms of `u mod 8`.
* `TauCeti.serreEps_eq_natCast_div_two_of_coe_eq_natCast`: `ε(m) = (m − 1)/2 mod 2` for a
  natural number `m` that is a unit of `ℤ_2`.
* `TauCeti.serreEps_eq_intCast_of_coe_eq_intCast`,
  `TauCeti.serreOmega_eq_intCast_of_coe_eq_intCast`:
  `ε(m) = (m − 1)/2 mod 2` and `ω(m) = (m² − 1)/8 mod 2` for an integer `m` that is a unit of `ℤ_2`.
* `TauCeti.serreEps_mul`, `TauCeti.serreOmega_mul`: `ε` and `ω` are homomorphisms to the
  additive group `ZMod 2`; `TauCeti.serreEps_pow`, `TauCeti.serreOmega_pow` are the power forms.
* `TauCeti.coe_neg_one_uzpow_serreEps`, `TauCeti.coe_neg_one_uzpow_serreOmega`: `(-1) ^ ε(u)` is
  `χ₄(u mod 4)` and `(-1) ^ ω(u)` is `χ₈(u mod 8)`.
* `TauCeti.serreEps_eq_zero_and_serreOmega_eq_zero_iff`: `ε(u) = ω(u) = 0` exactly when
  `u ≡ 1 mod 8`.
* `TauCeti.exists_eq_neg_one_pow_mul_five_pow_mul_sq`: `u = (-1) ^ ε(u) · 5 ^ ω(u) · w²`.
* `TauCeti.isSquare_coe_iff_mem_unitsPrincipal_three`: a unit of `ℤ_2` is a square in `ℚ_2`
  exactly when it lies in `U^(3) = 1 + 8ℤ_2`, and
  `TauCeti.isSquare_iff_serreEps_eq_zero_and_serreOmega_eq_zero` exactly when `ε(u) = ω(u) = 0`.
  For instance, `-15` is a square in `ℚ_2` (`TauCeti.isSquare_neg_fifteen_padicTwo`).

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter I, §3.2, Chapter II, §3.3, and Chapter III,
  §1.2.
-/

public section

open PadicInt (isUnit_iff_toZModPow_three_mul_self)

namespace TauCeti

/-- Serre's `ε(u) = (u − 1)/2 mod 2` for a unit `u` of `ℤ_2`, read off `u mod 8`. On the odd
residues `1, 3, 5, 7` it takes the values `0, 1, 0, 1`. -/
noncomputable def serreEps (u : ℤ_[2]ˣ) : ZMod 2 :=
  if PadicInt.toZModPow 3 (u : ℤ_[2]) = 3 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 7 then 1 else 0

/-- Serre's `ω(u) = (u² − 1)/8 mod 2` for a unit `u` of `ℤ_2`, read off `u mod 8`. On the odd
residues `1, 3, 5, 7` it takes the values `0, 1, 1, 0`. -/
noncomputable def serreOmega (u : ℤ_[2]ˣ) : ZMod 2 :=
  if PadicInt.toZModPow 3 (u : ℤ_[2]) = 3 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 5 then 1 else 0

/-- `ε` is a homomorphism from `ℤ_2ˣ` to the additive group `ZMod 2`. -/
theorem serreEps_mul (u v : ℤ_[2]ˣ) : serreEps (u * v) = serreEps u + serreEps v := by
  have key : ∀ x x' : ZMod (2 ^ 3), x * x = 1 → x' * x' = 1 →
      (if x * x' = 3 ∨ x * x' = 7 then (1 : ZMod 2) else 0) =
        (if x = 3 ∨ x = 7 then 1 else 0) + (if x' = 3 ∨ x' = 7 then 1 else 0) := by
    decide
  simpa only [serreEps, Units.val_mul, map_mul] using
    key _ _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)
      (isUnit_iff_toZModPow_three_mul_self.mp v.isUnit)

/-- `ω` is a homomorphism from `ℤ_2ˣ` to the additive group `ZMod 2`. -/
theorem serreOmega_mul (u v : ℤ_[2]ˣ) : serreOmega (u * v) = serreOmega u + serreOmega v := by
  have key : ∀ x x' : ZMod (2 ^ 3), x * x = 1 → x' * x' = 1 →
      (if x * x' = 3 ∨ x * x' = 5 then (1 : ZMod 2) else 0) =
        (if x = 3 ∨ x = 5 then 1 else 0) + (if x' = 3 ∨ x' = 5 then 1 else 0) := by
    decide
  simpa only [serreOmega, Units.val_mul, map_mul] using
    key _ _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)
      (isUnit_iff_toZModPow_three_mul_self.mp v.isUnit)

/-- `ε(u) = 1` exactly when `u` is `3` or `7` modulo `8`. -/
theorem serreEps_eq_one_iff (u : ℤ_[2]ˣ) :
    serreEps u = 1 ↔
      PadicInt.toZModPow 3 (u : ℤ_[2]) = 3 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 7 := by
  unfold serreEps
  split_ifs with h <;> simp [h]

/-- `ε(u) = 0` exactly when `u` is `1` or `5` modulo `8`. -/
theorem serreEps_eq_zero_iff (u : ℤ_[2]ˣ) :
    serreEps u = 0 ↔
      PadicInt.toZModPow 3 (u : ℤ_[2]) = 1 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 5 := by
  have key : ∀ x : ZMod (2 ^ 3), x * x = 1 →
      ((if x = 3 ∨ x = 7 then (1 : ZMod 2) else 0) = 0 ↔ x = 1 ∨ x = 5) := by
    decide
  exact key _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)

/-- `ω(u) = 1` exactly when `u` is `3` or `5` modulo `8`. -/
theorem serreOmega_eq_one_iff (u : ℤ_[2]ˣ) :
    serreOmega u = 1 ↔
      PadicInt.toZModPow 3 (u : ℤ_[2]) = 3 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 5 := by
  unfold serreOmega
  split_ifs with h <;> simp [h]

/-- `ω(u) = 0` exactly when `u` is `1` or `7` modulo `8`. -/
theorem serreOmega_eq_zero_iff (u : ℤ_[2]ˣ) :
    serreOmega u = 0 ↔
      PadicInt.toZModPow 3 (u : ℤ_[2]) = 1 ∨ PadicInt.toZModPow 3 (u : ℤ_[2]) = 7 := by
  have key : ∀ x : ZMod (2 ^ 3), x * x = 1 →
      ((if x = 3 ∨ x = 5 then (1 : ZMod 2) else 0) = 0 ↔ x = 1 ∨ x = 7) := by
    decide
  exact key _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)

/-- `5` is a unit of `ℤ_2`. -/
theorem isUnit_five_padicInt : IsUnit (5 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  exact_mod_cast PadicInt.norm_natCast_eq_one_iff.mpr (by norm_num)

/-- `7` is a unit of `ℤ_2`. -/
theorem isUnit_seven_padicInt : IsUnit (7 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  exact_mod_cast PadicInt.norm_natCast_eq_one_iff.mpr (by norm_num)

/-- `ε(5) = 0`, for the unit `5` of `ℤ_2`. -/
theorem serreEps_eq_zero_of_coe_eq_five {u : ℤ_[2]ˣ} (hu : (u : ℤ_[2]) = 5) :
    serreEps u = 0 := by
  have h : ¬((5 : ZMod (2 ^ 3)) = 3 ∨ (5 : ZMod (2 ^ 3)) = 7) := by decide
  simp [serreEps, hu, map_ofNat, h]

/-- A property `P` of the residue modulo `8` of a unit `u = m` of `ℤ_2` and of `m % 8` holds once
it holds for every residue `r < 8` that is a unit modulo `8`. -/
private theorem toZModPow_three_emod_cases {u : ℤ_[2]ˣ} {m : ℤ} (hu : (u : ℤ_[2]) = m)
    (P : ZMod (2 ^ 3) → ℤ → Prop) (h : ∀ r : ℕ, r < 8 → (r : ZMod (2 ^ 3)) * r = 1 → P r r) :
    P (PadicInt.toZModPow 3 (u : ℤ_[2])) (m % 8) := by
  have hunit := isUnit_iff_toZModPow_three_mul_self.mp u.isUnit
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg m (by norm_num : (8 : ℤ) ≠ 0))
  rw [hu, map_intCast, ← ZMod.intCast_mod m (2 ^ 3)] at hunit ⊢
  norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hunit ⊢
  rw [hr, Int.cast_natCast] at hunit ⊢
  exact h r (by omega) hunit

/-- `ε(m) = (m − 1)/2 mod 2` for a unit of `ℤ_2` that is an integer `m`. -/
theorem serreEps_eq_intCast_of_coe_eq_intCast {u : ℤ_[2]ˣ} {m : ℤ} (hu : (u : ℤ_[2]) = m) :
    serreEps u = (((m - 1) / 2 : ℤ) : ZMod 2) := by
  have h2 : (((m - 1) / 2 : ℤ) : ZMod 2) = (((m % 8 - 1) / 2 : ℤ) : ZMod 2) :=
    (ZMod.intCast_eq_intCast_iff' _ _ 2).2 (by omega)
  rw [serreEps, h2]
  exact toZModPow_three_emod_cases hu
    (fun x r ↦ (if x = 3 ∨ x = 7 then (1 : ZMod 2) else 0) = (((r - 1) / 2 : ℤ) : ZMod 2))
    (by decide)

/-- `ε(m) = ⌊m/2⌋ mod 2` for a unit of `ℤ_2` that is a natural number `m`; as `m` is odd, this
is Serre's `(m − 1)/2 mod 2`. -/
theorem serreEps_eq_natCast_div_two_of_coe_eq_natCast {u : ℤ_[2]ˣ} {m : ℕ}
    (hu : (u : ℤ_[2]) = m) :
    serreEps u = ((m / 2 : ℕ) : ZMod 2) := by
  have hodd : ¬2 ∣ m := PadicInt.isUnit_natCast_iff.1 (hu ▸ u.isUnit)
  rw [serreEps_eq_intCast_of_coe_eq_intCast (m := m) (by exact_mod_cast hu),
    show ((m : ℤ) - 1) / 2 = ((m / 2 : ℕ) : ℤ) by omega, Int.cast_natCast]

/-- `ω(5) = 1`, for the unit `5` of `ℤ_2`. -/
theorem serreOmega_eq_one_of_coe_eq_five {u : ℤ_[2]ˣ} (hu : (u : ℤ_[2]) = 5) :
    serreOmega u = 1 := by
  simp [serreOmega, hu, map_ofNat]

/-- `ω(m) = (m² − 1)/8 mod 2` for a unit of `ℤ_2` that is an integer `m`. -/
theorem serreOmega_eq_intCast_of_coe_eq_intCast {u : ℤ_[2]ˣ} {m : ℤ} (hu : (u : ℤ_[2]) = m) :
    serreOmega u = (((m ^ 2 - 1) / 8 : ℤ) : ZMod 2) := by
  -- Writing `m = 8 q + r`, `(m² − 1)/8 = (r² − 1)/8 + 2 (4 q² + q r)`.
  have h2 : (((m ^ 2 - 1) / 8 : ℤ) : ZMod 2) = ((((m % 8) ^ 2 - 1) / 8 : ℤ) : ZMod 2) := by
    have hm : m ^ 2 - 1 = ((m % 8) ^ 2 - 1) + 2 * (4 * (m / 8) ^ 2 + m / 8 * (m % 8)) * 8 := by
      conv_lhs => rw [← Int.emod_add_mul_ediv m 8]
      ring
    rw [hm, Int.add_mul_ediv_right _ _ (by norm_num)]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).2 ⟨-(4 * (m / 8) ^ 2 + m / 8 * (m % 8)),
      by ring⟩
  rw [serreOmega, h2]
  exact toZModPow_three_emod_cases hu
    (fun x r ↦ (if x = 3 ∨ x = 5 then (1 : ZMod 2) else 0) = (((r ^ 2 - 1) / 8 : ℤ) : ZMod 2))
    (by decide)

/-- `ε(1) = 0`. -/
@[simp]
theorem serreEps_one : serreEps 1 = 0 := by
  have h : ¬((1 : ZMod (2 ^ 3)) = 3 ∨ (1 : ZMod (2 ^ 3)) = 7) := by decide
  simp [serreEps, h]

/-- `ω(1) = 0`. -/
@[simp]
theorem serreOmega_one : serreOmega 1 = 0 := by
  have h : ¬((1 : ZMod (2 ^ 3)) = 3 ∨ (1 : ZMod (2 ^ 3)) = 5) := by decide
  simp [serreOmega, h]

/-- `ε(u ^ n) = n ε(u)`. -/
theorem serreEps_pow (u : ℤ_[2]ˣ) (n : ℕ) : serreEps (u ^ n) = n • serreEps u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, serreEps_mul, ih, succ_nsmul]

/-- `ω(u ^ n) = n ω(u)`. -/
theorem serreOmega_pow (u : ℤ_[2]ˣ) (n : ℕ) : serreOmega (u ^ n) = n • serreOmega u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, serreOmega_mul, ih, succ_nsmul]

/-- `ε(-1) = 1`. -/
@[simp]
theorem serreEps_neg_one : serreEps (-1) = 1 := by
  have h : (-1 : ZMod (2 ^ 3)) = 7 := by decide
  simp [serreEps, h]

/-- `ω(-1) = 0`. -/
@[simp]
theorem serreOmega_neg_one : serreOmega (-1) = 0 := by
  have h : ¬((-1 : ZMod (2 ^ 3)) = 3 ∨ (-1 : ZMod (2 ^ 3)) = 5) := by decide
  simp [serreOmega, h]

/-- The sign `(-1) ^ ε(u)` is Mathlib's character `χ₄` of `u mod 4`. -/
theorem coe_neg_one_uzpow_serreEps (u : ℤ_[2]ˣ) :
    (((-1 : ℤˣ) ^ serreEps u : ℤˣ) : ℤ) = ZMod.χ₄ (PadicInt.toZModPow 2 (u : ℤ_[2])) := by
  have key : ∀ x : ZMod (2 ^ 3), x * x = 1 →
      (((-1 : ℤˣ) ^ (if x = 3 ∨ x = 7 then (1 : ZMod 2) else 0) : ℤˣ) : ℤ) =
        ZMod.χ₄ (ZMod.castHom (pow_dvd_pow 2 (by norm_num : 2 ≤ 3)) (ZMod (2 ^ 2)) x) := by
    decide
  rw [← PadicInt.cast_toZModPow 2 3 (by norm_num)]
  exact key _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)

/-- The sign `(-1) ^ ω(u)` is Mathlib's character `χ₈` of `u mod 8`. -/
theorem coe_neg_one_uzpow_serreOmega (u : ℤ_[2]ˣ) :
    (((-1 : ℤˣ) ^ serreOmega u : ℤˣ) : ℤ) = ZMod.χ₈ (PadicInt.toZModPow 3 (u : ℤ_[2])) := by
  have key : ∀ x : ZMod (2 ^ 3), x * x = 1 →
      (((-1 : ℤˣ) ^ (if x = 3 ∨ x = 5 then (1 : ZMod 2) else 0) : ℤˣ) : ℤ) = ZMod.χ₈ x := by
    decide
  exact key _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)

/-- `ε` and `ω` both vanish exactly on the units `U^(3)` that are `1 mod 8`, which are the squares
of `ℤ_2ˣ` by `TauCeti.unitsPrincipal_three_eq_range_powMonoidHom_two`. -/
theorem serreEps_eq_zero_and_serreOmega_eq_zero_iff (u : ℤ_[2]ˣ) :
    serreEps u = 0 ∧ serreOmega u = 0 ↔ u ∈ unitsPrincipal 2 3 := by
  have key : ∀ x : ZMod (2 ^ 3), x * x = 1 →
      ((if x = 3 ∨ x = 7 then (1 : ZMod 2) else 0) = 0 ∧
        (if x = 3 ∨ x = 5 then (1 : ZMod 2) else 0) = 0 ↔ x = 1) := by
    decide
  rw [mem_unitsPrincipal_iff_toZModPow]
  exact key _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)

/-- **The square classes of `ℤ_2ˣ`.** Every unit `u` of `ℤ_2` is `(-1) ^ ε(u) · 5 ^ ω(u)` times
the square of a unit. -/
theorem exists_eq_neg_one_pow_mul_five_pow_mul_sq (u : ℤ_[2]ˣ) :
    ∃ w : ℤ_[2]ˣ, (u : ℤ_[2]) = (-1) ^ (serreEps u).val * 5 ^ (serreOmega u).val * w ^ 2 := by
  set r : ℤ_[2] := (-1) ^ (serreEps u).val * 5 ^ (serreOmega u).val
  have key : ∀ x : ZMod (2 ^ 3), x * x = 1 →
      x = (-1) ^ (if x = 3 ∨ x = 7 then (1 : ZMod 2) else 0).val *
        5 ^ (if x = 3 ∨ x = 5 then (1 : ZMod 2) else 0).val := by
    decide
  -- `u` and `r` have the same residue modulo `8`, so `u r⁻¹ ∈ U^(3)` is a square.
  have hres : PadicInt.toZModPow 3 (u : ℤ_[2]) = PadicInt.toZModPow 3 r := by
    simpa [r, serreEps, serreOmega, map_ofNat] using
      key _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit)
  obtain ⟨w, hw, hw'⟩ := PadicInt.exists_eq_sq_mul_of_toZModPow_three_eq u.isUnit hres.symm
  exact ⟨hw.unit, by simp [hw', mul_comm]⟩

/-- **Squares of `2`-adic units in `ℚ_2`.** A unit of `ℤ_2` is a square in `ℚ_2` exactly when it is
`1 mod 8`. -/
theorem isSquare_coe_iff_mem_unitsPrincipal_three (u : ℤ_[2]ˣ) :
    IsSquare ((u : ℤ_[2]) : ℚ_[2]) ↔ u ∈ unitsPrincipal 2 3 := by
  constructor
  · rintro ⟨b, hb⟩
    have hb1 : ‖b‖ = 1 := by
      have h : ‖b‖ * ‖b‖ = 1 := by
        rw [← norm_mul, ← hb, ← PadicInt.norm_def, PadicInt.norm_units]
      nlinarith [norm_nonneg b]
    have hc : (u : ℤ_[2]) = PadicInt.mkUnits hb1 * PadicInt.mkUnits hb1 :=
      PadicInt.ext (by push_cast [PadicInt.mkUnits_eq]; exact hb)
    have key : ∀ x z : ZMod (2 ^ 3), x * x = 1 → z * z = x → x = 1 := by decide
    rw [mem_unitsPrincipal_iff_toZModPow]
    exact key _ _ (isUnit_iff_toZModPow_three_mul_self.mp u.isUnit) (by rw [hc, map_mul])
  · intro hu
    rw [unitsPrincipal_three_eq_range_powMonoidHom_two] at hu
    obtain ⟨w, rfl⟩ := hu
    exact ⟨w, by simp [pow_two]⟩

/-- `-15` is a square in `ℚ_2`, since it is `1 mod 8`. -/
theorem isSquare_neg_fifteen_padicTwo : IsSquare (-15 : ℚ_[2]) := by
  have hu : IsUnit (-15 : ℤ_[2]) := by
    refine IsUnit.neg ?_
    rw [PadicInt.isUnit_iff]
    exact_mod_cast PadicInt.norm_natCast_eq_one_iff.mpr (by norm_num)
  have h := (isSquare_coe_iff_mem_unitsPrincipal_three hu.unit).2
    (mem_unitsPrincipal_iff_toZModPow.2 (by rw [IsUnit.unit_spec, map_neg, map_ofNat]; decide))
  rw [IsUnit.unit_spec] at h
  exact_mod_cast h

/-- A unit `u` of `ℤ_2` is a square of `ℚ_2ˣ` exactly when `ε(u) = ω(u) = 0`. -/
theorem isSquare_iff_serreEps_eq_zero_and_serreOmega_eq_zero {a : ℚ_[2]ˣ} {u : ℤ_[2]ˣ}
    (ha : (a : ℚ_[2]) = u) : IsSquare a ↔ serreEps u = 0 ∧ serreOmega u = 0 := by
  rw [← Units.isSquare_coe_iff, ha, isSquare_coe_iff_mem_unitsPrincipal_three,
    serreEps_eq_zero_and_serreOmega_eq_zero_iff]

end TauCeti
