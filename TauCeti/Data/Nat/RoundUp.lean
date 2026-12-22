/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Common

/-!
# Rounding a natural number up to a multiple

* `Nat.exists_dvd_between_of_pos`: rounding `M` up to a multiple of a positive `q` overshoots by
  less than `q`.
* `Nat.mul_sub_one_div`: the floor quotient just below a multiple of a positive divisor.
* `Nat.mul_ceil_mul_div_le`: a ceiling bound for rounding a scaled input up to a multiple.
* `Nat.ceil_sub_one_mul_div_eq_zero_of_nonpos`: the ceiling of `(p - 1) * x / p` vanishes for
  `x ≤ 0`.
-/

public section

namespace Nat

/-- Rounding `M` up to a multiple of `q` overshoots by less than `q`. -/
theorem exists_dvd_between_of_pos {q : ℕ} (hq : 0 < q) (M : ℕ) :
    ∃ m, q ∣ m ∧ M ≤ m ∧ m < M + q := by
  refine ⟨q * ((M + q - 1) / q), ⟨_, rfl⟩, ?_, ?_⟩
  · have hrem := Nat.mod_lt (M + q - 1) hq
    have hdiv := Nat.mod_add_div (M + q - 1) q
    omega
  · have := Nat.mul_div_le (M + q - 1) q
    omega

/-- For positive `n`, the floor quotient of `i * n - 1` by `n` is `i - 1`. -/
theorem mul_sub_one_div {n i : ℕ} (hn : 0 < n) : (i * n - 1) / n = i - 1 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  simpa only [Nat.zero_add, Nat.zero_div, Nat.mul_comm n i] using
    Nat.mul_sub_div 0 n i (Nat.mul_pos hn hi)

/-- The natural ceiling of `m * x / p`, scaled by `p`, is at most `m * ⌈x⌉₊ + (p - 1)`. -/
theorem mul_ceil_mul_div_le {R : Type*} [DivisionSemiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorSemiring R] (m p : ℕ) (x : R) :
    p * ⌈(m : R) * x / p⌉₊ ≤ m * ⌈x⌉₊ + (p - 1) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  obtain ⟨_, ⟨k, rfl⟩, hlo, hhi⟩ := Nat.exists_dvd_between_of_pos hp (m * ⌈x⌉₊)
  have hloR : (m : R) * ⌈x⌉₊ ≤ (k : R) * p := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, Nat.mul_comm k p]
    exact_mod_cast hlo
  have hk : ⌈(m : R) * x / p⌉₊ ≤ k := Nat.ceil_le.mpr <|
    (div_le_iff₀ (Nat.cast_pos.mpr hp)).2 <| calc
      _ ≤ (m : R) * ⌈x⌉₊ := mul_le_mul_of_nonneg_left (Nat.le_ceil x) (Nat.cast_nonneg m)
      _ ≤ _ := hloR
  calc
    _ ≤ p * k := by gcongr
    _ ≤ _ := by omega

/-- The natural ceiling of `(p - 1) * x / p` vanishes for `x ≤ 0`. -/
theorem ceil_sub_one_mul_div_eq_zero_of_nonpos {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorSemiring R] (p : ℕ) {x : R} (hx : x ≤ 0) :
    ⌈((p : R) - 1) * x / p⌉₊ = 0 := by
  rcases p.eq_zero_or_pos with rfl | hp
  · simp
  exact Nat.ceil_eq_zero.2 <| div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (by exact_mod_cast hp)) hx) (Nat.cast_nonneg p)

end Nat
