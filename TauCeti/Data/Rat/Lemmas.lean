/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Insert
import Mathlib.Tactic.NormNum

/-!
# Numerator and bounded-height lemmas for rational numbers

This module records elementary rational-number lemmas complementing `Mathlib.Data.Rat.Lemmas`:
the numerator formula `Rat.add_intCast_num` for shifting a rational by an integer (the numerator
counterpart to Mathlib's `Rat.add_intCast_den`), and the height-one characterization
`Rat.abs_num_le_one_and_den_le_one_iff`, and the integrality criterion
`Rat.intCast_div_intCast_mem_range_iff`. It also records that the sum of two denominators is
positive in `ℚ` (`Rat.den_add_den_pos`), the nonvanishing used when two fractions are combined over
the sum of their denominators.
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

/-- A rational number whose positive power is an integer is an integer. -/
theorem exists_int_of_pow_eq_intCast {q : ℚ} {k : ℕ} (hk : k ≠ 0) {n : ℤ} (h : q ^ k = n) :
    ∃ m : ℤ, (m : ℚ) = q := by
  have hden : q.den ^ k = 1 := by
    have := congrArg Rat.den h
    rwa [Rat.den_pow, Rat.den_intCast] at this
  have hden1 : q.den = 1 := Nat.dvd_one.mp ((dvd_pow_self _ hk).trans (dvd_of_eq hden))
  exact ⟨q.num, Rat.intCast_num_of_den_eq_one hden1⟩

end Rat
