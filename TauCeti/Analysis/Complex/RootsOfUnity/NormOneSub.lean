/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# The distance from `1` to a real multiple of a root of unity

Let `z ≠ 1` be a complex `m`-th root of unity. The points `z y` with a real number `y ≥ 0` form a
ray which does not contain `1`. This file bounds the distance `‖1 - z‖` from below by `2 / m` and
the distance `‖1 - z y‖` by `1 / m`. It also compares the distances for two values of `y`.

## Main results

* `Complex.two_div_natCast_le_norm_one_sub`: `2 / m ≤ ‖1 - z‖`.
* `Complex.inv_natCast_le_norm_one_sub_mul`: `1 / m ≤ ‖1 - z y‖` for `y ≥ 0`.
* `Complex.norm_one_sub_mul_le_mul_exp`: `‖1 - z v‖ ≤ ‖1 - z y‖ exp(m (y - v))` for `v ≤ y` and
  `0 ≤ y`.
-/

public section

open Finset

namespace Complex

variable {m : ℕ}

/-- An `m`-th root of unity `z ≠ 1` satisfies `2 / m ≤ ‖1 - z‖`. -/
theorem two_div_natCast_le_norm_one_sub {z : ℂ} (hz : z ^ m = 1) (hz₁ : z ≠ 1) :
    (2 : ℝ) / m ≤ ‖1 - z‖ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hgeom : ∑ k ∈ range m, z ^ k = 0 := by
    have h := geom_sum_mul z m
    rw [hz, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hz₁)
  have hpow (k : ℕ) : ‖1 - z ^ k‖ ≤ k * ‖1 - z‖ := by
    simpa using TauCeti.norm_pow_sub_pow_le (n := k) (norm_one (α := ℂ)).le
      (norm_eq_one_of_pow_eq_one hz hm).le
  have hgauss : (∑ k ∈ range m, (k : ℝ)) * 2 = m * (m - 1) := by
    have h := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two m)
    push_cast [Nat.cast_pred (Nat.pos_of_ne_zero hm)] at h
    exact h
  -- The sum of all `1 - z ^ k` with `k < m` is `m`, so `1 - z` is not small.
  have hsum : (m : ℝ) ≤ (∑ k ∈ range m, (k : ℝ)) * ‖1 - z‖ := by
    calc (m : ℝ) = ‖∑ k ∈ range m, (1 - z ^ k)‖ := by simp [sum_sub_distrib, hgeom]
      _ ≤ ∑ k ∈ range m, (k : ℝ) * ‖1 - z‖ := norm_sum_le_of_le _ fun k _ ↦ hpow k
      _ = (∑ k ∈ range m, (k : ℝ)) * ‖1 - z‖ := (sum_mul _ _ _).symm
  have h : (m : ℝ) * 2 ≤ m * ((m - 1) * ‖1 - z‖) := by
    calc (m : ℝ) * 2 ≤ (∑ k ∈ range m, (k : ℝ)) * ‖1 - z‖ * 2 := by gcongr
      _ = (∑ k ∈ range m, (k : ℝ)) * 2 * ‖1 - z‖ := by ring
      _ = m * ((m - 1) * ‖1 - z‖) := by rw [hgauss, mul_assoc]
  rw [div_le_iff₀ hm']
  linarith [le_of_mul_le_mul_left h hm', norm_nonneg (1 - z)]

/-- An `m`-th root of unity `z ≠ 1` satisfies `1 / m ≤ ‖1 - z y‖` for every real `y ≥ 0`. -/
theorem inv_natCast_le_norm_one_sub_mul {z : ℂ} (hz : z ^ m = 1) (hz₁ : z ≠ 1) {y : ℝ}
    (hy : 0 ≤ y) : (m : ℝ)⁻¹ ≤ ‖1 - z * y‖ := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  have hnorm : ‖z‖ = 1 := norm_eq_one_of_pow_eq_one hz hm
  have hreal : |1 - y| ≤ ‖1 - z * y‖ := by
    simpa [hnorm, abs_of_nonneg hy] using abs_norm_sub_norm_le (1 : ℂ) (z * y)
  have htwo : ‖1 - z‖ ≤ 2 * ‖1 - z * y‖ := by
    calc ‖1 - z‖ = ‖(1 - z * y) - z * ((1 - y : ℝ) : ℂ)‖ := by
          congr 1
          push_cast
          ring
      _ ≤ ‖1 - z * y‖ + ‖z * ((1 - y : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ = ‖1 - z * y‖ + |1 - y| := by
          rw [norm_mul, hnorm, one_mul, norm_real, Real.norm_eq_abs]
      _ ≤ 2 * ‖1 - z * y‖ := by linarith
  have h := (two_div_natCast_le_norm_one_sub hz hz₁).trans htwo
  rw [div_eq_mul_inv] at h
  linarith

/-- Let `z ≠ 1` be an `m`-th root of unity and let `v ≤ y` be real numbers with `0 ≤ y`. Then the
norm of `1 - z v` is at most `exp(m (y - v))` times the norm of `1 - z y`. -/
theorem norm_one_sub_mul_le_mul_exp {z : ℂ} (hm : m ≠ 0) (hz : z ^ m = 1) (hz₁ : z ≠ 1) {v y : ℝ}
    (hy : 0 ≤ y) (hvy : v ≤ y) :
    ‖1 - z * v‖ ≤ ‖1 - z * y‖ * Real.exp (m * (y - v)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  have hone : 1 ≤ ‖1 - z * y‖ * m :=
    (inv_le_iff_one_le_mul₀ hm').1 (inv_natCast_le_norm_one_sub_mul hz hz₁ hy)
  calc ‖1 - z * v‖ = ‖(1 - z * y) + z * ((y - v : ℝ) : ℂ)‖ := by
        congr 1
        push_cast
        ring
    _ ≤ ‖1 - z * y‖ + 1 * (y - v) := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_mul, norm_eq_one_of_pow_eq_one hz hm, norm_real,
          Real.norm_of_nonneg (sub_nonneg.2 hvy)]
    _ ≤ ‖1 - z * y‖ + ‖1 - z * y‖ * m * (y - v) := by
        gcongr
    _ = ‖1 - z * y‖ * (m * (y - v) + 1) := by ring
    _ ≤ ‖1 - z * y‖ * Real.exp (m * (y - v)) := by
        gcongr
        exact Real.add_one_le_exp _

end Complex
