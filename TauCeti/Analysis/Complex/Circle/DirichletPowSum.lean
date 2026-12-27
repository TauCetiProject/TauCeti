/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Large power sums at a point of the unit circle

Let `z = exp (t i)` be a point of the unit circle and let `0 < L`. Dirichlet's approximation
theorem in Mathlib's form `Real.exists_int_int_abs_mul_sub_le` gives a step `0 < d < 4 L` and an
integer `j` with `|d t - 2 π j| * L ≤ π / 2`. The cosine-sum bound
`Real.div_two_le_sum_range_cos_mul`, which rests on Jordan's inequality in Mathlib's form
`Real.one_sub_mul_le_cos`, then gives `L / 2` as a lower bound for the real part of
`∑ k < L, z ^ (k d)`.

## Main statements

* `Complex.exists_div_two_le_norm_sum_range_pow_mul`: for `‖z‖ = 1` and `0 < L`, some
  `0 < d < 4 L` has `L / 2 ≤ ‖∑ k < L, z ^ (k d)‖`.
-/

public section

open Finset Real

/-- For a point `z` of the unit circle and `0 < L`, some `0 < d < 4 L` has
`L / 2 ≤ ‖∑ k < L, z ^ (k d)‖`. -/
theorem Complex.exists_div_two_le_norm_sum_range_pow_mul {z : ℂ} (hz : ‖z‖ = 1) {L : ℕ}
    (hL : 0 < L) :
    ∃ d, 0 < d ∧ d < 4 * L ∧ (L : ℝ) / 2 ≤ ‖∑ k ∈ range L, z ^ (k * d)‖ := by
  obtain ⟨t, rfl⟩ := (Complex.norm_eq_one_iff z).1 hz
  have hD : (((4 * L - 1 : ℕ) : ℝ) + 1) = 4 * L := by
    have h : 4 * L - 1 + 1 = 4 * L := by omega
    exact_mod_cast h
  obtain ⟨j, k, hk0, hkD, hjk⟩ :=
    Real.exists_int_int_abs_mul_sub_le (t / (2 * π)) (n := 4 * L - 1) (by omega)
  rw [hD] at hjk
  lift k to ℕ using hk0.le
  push_cast at hjk
  refine ⟨k, by exact_mod_cast hk0, by omega, ?_⟩
  set φ : ℝ := k * t - j * (2 * π) with hφ
  have hφL : |φ| * L ≤ π / 2 := by
    have h1 : φ = 2 * π * ((k : ℝ) * (t / (2 * π)) - j) := by
      rw [hφ]
      field_simp
    have h2 : |φ| = 2 * π * |(k : ℝ) * (t / (2 * π)) - j| := by
      rw [h1, abs_mul, abs_of_pos (by positivity)]
    rw [h2]
    have h3 : |(k : ℝ) * (t / (2 * π)) - j| * L ≤ 1 / 4 := by
      calc |(k : ℝ) * (t / (2 * π)) - j| * L ≤ 1 / (4 * L) * L := by gcongr
        _ = 1 / 4 := by field_simp
    nlinarith [Real.pi_pos]
  refine (Real.div_two_le_sum_range_cos_mul hφL).trans (le_trans (le_of_eq ?_) (re_le_norm _))
  rw [re_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have hcast : ((m * k : ℕ) : ℂ) * (t * I) = ((m * k * t : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [← Complex.exp_natCast_mul, hcast, exp_ofReal_mul_I_re,
    ← Real.cos_add_int_mul_two_pi _ (m * j)]
  congr 1
  rw [hφ]
  push_cast
  ring
