/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Insert
public import Mathlib.Order.Bounds.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Numerator and bounded-height lemmas for rational numbers

This module records elementary rational-number lemmas complementing `Mathlib.Data.Rat.Lemmas`:
the numerator formula `Rat.add_intCast_num` for shifting a rational by an integer (the numerator
counterpart to Mathlib's `Rat.add_intCast_den`), and the height-one characterization
`Rat.abs_num_le_one_and_den_le_one_iff`, and the integrality criterion
`Rat.intCast_div_intCast_mem_range_iff`. It also records that the sum of two denominators is
positive in `ℚ` (`Rat.den_add_den_pos`), the nonvanishing used when two fractions are combined over
the sum of their denominators, that every rational number is of the form `-N + k / m` with its
denominator `m` and natural numbers `N` and `k` (`Rat.exists_eq_neg_add_mul_inv_den`), that `2` is
not a square in `ℚ` (`Rat.not_isSquare_two`), and that `{x : ℚ | x ^ 2 < 2}` has no least upper
bound (`Rat.not_isLUB_setOf_sq_lt_two`).
-/

public section

namespace Rat

/-- Shifting a rational number `q` by an integer `n` adds `n * q.den` to its numerator. -/
@[simp]
theorem add_intCast_num (q : ℚ) (n : ℤ) : (q + n).num = q.num + n * q.den := by
  have h := Rat.add_num_den' q (n : ℚ)
  simp only [Rat.den_intCast, Nat.cast_one, mul_one, Rat.num_intCast, Rat.add_intCast_den] at h
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr q.den_nz) h

/-- A rational number satisfies `|q.num| ≤ 1` and `q.den ≤ 1` if and only if `q ∈ {-1, 0, 1}`. -/
theorem abs_num_le_one_and_den_le_one_iff {q : ℚ} :
    |q.num| ≤ 1 ∧ q.den ≤ 1 ↔ q ∈ ({-1, 0, 1} : Set ℚ) := by
  refine ⟨fun ⟨hnum, hden⟩ ↦ ?_, ?_⟩
  · rw [← Rat.intCast_num_of_den_eq_one (Nat.le_antisymm hden q.den_pos)]
    rw [abs_le] at hnum
    rcases (by omega : q.num = -1 ∨ q.num = 0 ∨ q.num = 1) with h | h | h <;> simp [h]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl) <;> norm_num

/-- A quotient `n / m` of integers with `m ≠ 0` is an integer exactly when `m ∣ n`. -/
theorem intCast_div_intCast_mem_range_iff {m : ℤ} (hm : m ≠ 0) (n : ℤ) :
    (n : ℚ) / m ∈ Set.range ((↑) : ℤ → ℚ) ↔ m ∣ n := by
  rw [← den_div_intCast_eq_one_iff n m hm, den_eq_one_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ by simp [← hk], fun h ↦ ⟨_, h⟩⟩

/-- The sum of the denominators of two rational numbers, cast to `ℚ`, is positive. -/
theorem den_add_den_pos (x y : ℚ) : (0 : ℚ) < (x.den : ℚ) + y.den :=
  add_pos (Nat.cast_pos.2 x.den_pos) (Nat.cast_pos.2 y.den_pos)

/-- Every rational number is of the form `-N + k / m` with its denominator `m` and natural numbers
`N` and `k`. -/
theorem exists_eq_neg_add_mul_inv_den (r : ℚ) : ∃ N k : ℕ, r = -N + k * (r.den : ℚ)⁻¹ := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (a := r.num + r.num.natAbs * r.den) <| by
    nlinarith [neg_abs_le r.num, r.den_pos, abs_nonneg r.num, Int.natCast_natAbs r.num]
  have hk : (r.num : ℚ) + r.num.natAbs * r.den = k := by
    simpa using congrArg (Int.cast (R := ℚ)) hk
  refine ⟨r.num.natAbs, k, ?_⟩
  rw [← hk, add_mul, mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 r.den_ne_zero), ← div_eq_mul_inv,
    num_div_den]
  ring

/-- The rational number `2` is not a square. -/
theorem not_isSquare_two : ¬ IsSquare (2 : ℚ) := by norm_num

/-- The set of rational numbers `x` with `x ^ 2 < 2` has no least upper bound in `ℚ`. -/
theorem not_isLUB_setOf_sq_lt_two (s : ℚ) : ¬ IsLUB {x : ℚ | x ^ 2 < 2} s := by
  intro hs
  have hs0 : 0 ≤ s := hs.1 (by norm_num : (0 : ℚ) ^ 2 < 2)
  rcases lt_trichotomy (s ^ 2) 2 with h | h | h
  · obtain ⟨q, hq, hsq, hq2⟩ := exists_rat_pow_btwn two_ne_zero h two_pos
    exact (lt_of_pow_lt_pow_left₀ 2 hq.le (by simpa using hsq)).not_ge (hs.1 (by simpa using hq2))
  · exact not_isSquare_two ⟨s, by rw [← sq, h]⟩
  · obtain ⟨q, hq, h2q, hqs⟩ := exists_rat_pow_btwn two_ne_zero h (two_pos.trans h)
    refine (lt_of_pow_lt_pow_left₀ 2 hs0 (by simpa using hqs)).not_ge (hs.2 fun x hx => ?_)
    exact (lt_of_pow_lt_pow_left₀ 2 hq.le (hx.trans (by simpa using h2q))).le

end Rat
