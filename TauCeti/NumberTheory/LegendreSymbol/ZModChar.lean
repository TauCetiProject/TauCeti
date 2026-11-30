/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import TauCeti.Data.ZMod.Divisibility
import TauCeti.Data.ZMod.Units

/-!
# Parity and vanishing of the characters `χ₄` and `χ₈`

This file adds to Mathlib's `ZMod.χ₄` and `ZMod.χ₈` the facts that `χ₄` is odd and `χ₈` is even,
in the form used under reflection `b ↦ b'` with `n ∣ b + b'`, together with `χ₄ a ^ 2 = 1` for odd
`a`, the normalization `a * χ₄ a ≡ 1 (mod 4)` for odd integers, the description of the
zeros of `χ₈`, and the formula `χ₈ a = (-1) ^ ((a² - 1) / 8)` for odd integers.

## Main statements

* `ZMod.χ₄_neg`, `ZMod.χ₈_neg`: `χ₄` is odd and `χ₈` is even.
* `ZMod.χ₄_two_mul_add_one`: `χ₄ (2 v + 1) = (-1) ^ v`.
* `ZMod.χ₄_natCast_eq_neg_of_dvd_add`, `ZMod.χ₈_natCast_eq_of_dvd_add`: the same statements for
  natural numbers `b`, `b'` with `4 ∣ b + b'`, respectively `8 ∣ b + b'`.
* `ZMod.χ₈_natAbs`: `χ₈ |b| = χ₈ b` for `b : ℤ`.
* `ZMod.χ₄_intCast_sq`, `ZMod.χ₄_natCast_mul_self`: `χ₄ a ^ 2 = 1` for odd `a`.
* `ZMod.sq_intCast_χ₄_eq_one`: for odd `a : ℤ`, `((χ₄ a : ℤ) : R) ^ 2 = 1` in any ring.
* `ZMod.inv_intCast_χ₄`: `((χ₄ a : ℤ) : R)⁻¹ = (χ₄ a : ℤ)` in any division ring, for every integer
  `a`.
* `ZMod.int_mul_χ₄_modEq_one`: sign-normalizing an odd integer gives `1` modulo `4`.
* `ZMod.χ₈_intCast_eq_zero_iff`: `χ₈ a = 0` exactly when `a` is even.
* `ZMod.χ₈_intCast_eq_negOnePow`: `χ₈ a = (-1) ^ ((a² - 1) / 8)` for odd `a`.
-/

public section

namespace ZMod

/-- The character `χ₄` is odd. -/
theorem χ₄_neg (x : ZMod 4) : χ₄ (-x) = -χ₄ x := by
  revert x
  decide

/-- The character `χ₈` is even. -/
theorem χ₈_neg (x : ZMod 8) : χ₈ (-x) = χ₈ x := by
  revert x
  decide

/-- If `4 ∣ b + b'`, then `χ₄ b' = -χ₄ b`, since `χ₄` is odd. -/
theorem χ₄_natCast_eq_neg_of_dvd_add {b b' : ℕ} (h : 4 ∣ b + b') : χ₄ b' = -χ₄ b := by
  rw [natCast_eq_neg_of_dvd_add h, χ₄_neg]

/-- If `8 ∣ b + b'`, then `χ₈ b' = χ₈ b`, since `χ₈` is even. -/
theorem χ₈_natCast_eq_of_dvd_add {b b' : ℕ} (h : 8 ∣ b + b') : χ₈ b' = χ₈ b := by
  rw [natCast_eq_neg_of_dvd_add h, χ₈_neg]

/-- Since `χ₈` is even, `χ₈ |b| = χ₈ b` for every integer `b`. -/
theorem χ₈_natAbs (b : ℤ) : χ₈ (b.natAbs : ZMod 8) = χ₈ b := by
  rcases Int.natAbs_eq b with h | h
  · rw [← Int.cast_natCast, ← h]
  · rw [← Int.cast_natCast, ← neg_eq_iff_eq_neg.mpr h, Int.cast_neg, χ₈_neg]

/-- The first supplement at `2 v + 1`: `χ₄ (2 v + 1) = (-1) ^ v`. -/
theorem χ₄_two_mul_add_one (v : ℕ) : χ₄ ((2 * v + 1 : ℕ) : ZMod 4) = (-1) ^ v := by
  rw [χ₄_eq_neg_one_pow (Nat.odd_iff.mp (odd_two_mul_add_one v)),
    show (2 * v + 1) / 2 = v by omega]

/-- For odd `a : ℤ`, `χ₄ a ^ 2 = 1`. -/
theorem χ₄_intCast_sq {a : ℤ} (ha : Odd a) : χ₄ a ^ 2 = 1 := by
  have hu : IsUnit (a : ZMod 4) := by simpa using ZMod.isUnit_intCast_two_pow_of_odd 2 ha
  rw [← χ₄.pow_apply' two_ne_zero, isQuadratic_χ₄.sq_eq_one, MulChar.one_apply hu]

/-- For odd `a`, `χ₄ a * χ₄ a = 1`. -/
theorem χ₄_natCast_mul_self {a : ℕ} (ha : Odd a) : χ₄ a * χ₄ a = 1 := by
  simpa [pow_two] using χ₄_intCast_sq ha.natCast

/-- For odd `a : ℤ`, the cast `((χ₄ a : ℤ) : R)` in any ring squares to `1`. -/
theorem sq_intCast_χ₄_eq_one {R : Type*} [Ring R] {a : ℤ} (ha : Odd a) :
    ((χ₄ a : ℤ) : R) ^ 2 = 1 := by
  rw [← Int.cast_pow, χ₄_intCast_sq ha, Int.cast_one]

/-- The cast `((χ₄ a : ℤ) : R)` in any division ring equals its own inverse (taking values in
`{-1, 0, 1}`). -/
theorem inv_intCast_χ₄ {R : Type*} [DivisionRing R] (a : ℤ) :
    ((χ₄ a : ℤ) : R)⁻¹ = (χ₄ a : ℤ) := by
  rcases Int.even_or_odd a with ha | ha
  · rw [χ₄_int_eq_if_mod_four, ite_eq_left (Int.even_iff.mp ha)]
    simp
  · exact inv_eq_of_mul_eq_one_left (by rw [← sq, sq_intCast_χ₄_eq_one ha])

/-- Multiplying an odd integer by its `χ₄` value gives its unique sign choice congruent to
`1` modulo `4`. -/
theorem int_mul_χ₄_modEq_one {m : ℤ} (hm : Odd m) : m * χ₄ m ≡ 1 [ZMOD 4] := by
  have hm2 := Int.odd_iff.mp hm
  rw [χ₄_int_eq_if_mod_four, ite_eq_right (by omega)]
  split_ifs with h
  · simpa [Int.ModEq] using h
  · simp only [mul_neg_one, Int.ModEq]
    omega

/-- The character `χ₈` vanishes exactly at the even integers. -/
theorem χ₈_intCast_eq_zero_iff (a : ℤ) : χ₈ a = 0 ↔ 2 ∣ a := by
  rw [χ₈_int_eq_if_mod_eight, Int.dvd_iff_emod_eq_zero]
  split_ifs <;> simp_all

/-- For odd `a`, `χ₈ a = (-1) ^ ((a² - 1) / 8)`, the classical form of the second supplement to
quadratic reciprocity. -/
theorem χ₈_intCast_eq_negOnePow {a : ℤ} (ha : Odd a) :
    (χ₈ a : ℤ) = ((a ^ 2 - 1) / 8).negOnePow := by
  -- Write `a = 8 m + r` with `r ∈ {1, 3, 5, 7}` and compute `(a² - 1) / 8` in each case.
  obtain ⟨m, r, hr0, hr8, rfl⟩ : ∃ m r : ℤ, 0 ≤ r ∧ r < 8 ∧ a = 8 * m + r :=
    ⟨a / 8, a % 8, Int.emod_nonneg _ (by norm_num), Int.emod_lt_of_pos _ (by norm_num), by omega⟩
  have hdiv (c : ℤ) (h : (8 * m + r) ^ 2 - 1 = 8 * c) : ((8 * m + r) ^ 2 - 1) / 8 = c := by
    rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hr : r = 1 ∨ r = 3 ∨ r = 5 ∨ r = 7 := by
    obtain ⟨t, ht⟩ := ha
    omega
  rw [χ₈_int_eq_if_mod_eight]
  rcases hr with rfl | rfl | rfl | rfl
  · rw [hdiv (8 * m ^ 2 + 2 * m) (by ring), Int.negOnePow_even _ ⟨4 * m ^ 2 + m, by ring⟩]
    split_ifs <;> first | rfl | omega
  · rw [hdiv (8 * m ^ 2 + 6 * m + 1) (by ring), Int.negOnePow_odd _ ⟨4 * m ^ 2 + 3 * m, by ring⟩]
    split_ifs <;> first | rfl | omega
  · rw [hdiv (8 * m ^ 2 + 10 * m + 3) (by ring),
      Int.negOnePow_odd _ ⟨4 * m ^ 2 + 5 * m + 1, by ring⟩]
    split_ifs <;> first | rfl | omega
  · rw [hdiv (8 * m ^ 2 + 14 * m + 6) (by ring),
      Int.negOnePow_even _ ⟨4 * m ^ 2 + 7 * m + 3, by ring⟩]
    split_ifs <;> first | rfl | omega

end ZMod
