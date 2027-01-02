/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The scale `exp (c √(log x))`

The de la Vallée Poussin error term in the prime number theorem saves a factor
`exp (c √(log x))`. This file compares that scale with powers of `x` and of `log x`.

## Main results

* `Real.exp_mul_sqrt_log_le`: `exp (c √(log x)) ≤ exp (c² / 2) √x` for `x ≥ 1`, since
  `c s ≤ c² / 2 + s² / 2`.
* `Real.sqrt_le_mul_exp_neg_mul_sqrt_log`: equivalently `√x ≤ exp (c² / 2) x exp (-c √(log x))`.
* `Real.exists_mul_exp_neg_mul_sqrt_log_le`: for `c > 0` and every real `A`, the saving
  `exp (-c √(log x))` beats `(log x)^(-A)`: `x exp (-c √(log x)) ≤ M x / (log x)^A` for `x ≥ 2`.
* `Real.log_le_two_mul_mul_sqrt_log_of_le_rpow`: if `0 < y ≤ (log x)^B` with `B ≥ 0` and `x > 1`,
  then `log y ≤ 2 B √(log x)`. So a range `q ≤ (log x)^B` lies inside `log q ≤ b √(log x)`.
-/

public section

namespace Real

/-- `exp (c √(log x)) ≤ exp (c² / 2) √x` for `x ≥ 1`, since `c s ≤ c² / 2 + s² / 2`. -/
theorem exp_mul_sqrt_log_le (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    exp (c * √(log x)) ≤ exp (c ^ 2 / 2) * √x := by
  have hL := log_nonneg hx
  rw [← exp_log (sqrt_pos.2 (by linarith : 0 < x)), log_sqrt (by linarith), ← exp_add]
  refine exp_le_exp.2 ?_
  nlinarith [sq_nonneg (c - √(log x)), sq_sqrt hL]

/-- `√x ≤ exp (c² / 2) x exp (-c √(log x))` for `x ≥ 1`. -/
theorem sqrt_le_mul_exp_neg_mul_sqrt_log (c : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    √x ≤ exp (c ^ 2 / 2) * x * exp (-c * √(log x)) := by
  set s := √(log x)
  calc
    √x = √x * (exp (c * s) * exp (-c * s)) := by
      rw [← exp_add, show c * s + -c * s = 0 by ring, exp_zero, mul_one]
    _ ≤ √x * (exp (c ^ 2 / 2) * √x * exp (-c * s)) := by
      gcongr
      exact exp_mul_sqrt_log_le c hx
    _ = exp (c ^ 2 / 2) * (√x * √x) * exp (-c * s) := by ring
    _ = _ := by rw [mul_self_sqrt (by linarith)]

/-- For `c > 0` and every real `A`, there is `M ≥ 0` with
`x exp (-c √(log x)) ≤ M x / (log x)^A` for every `x ≥ 2`. -/
theorem exists_mul_exp_neg_mul_sqrt_log_le (A : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ M, 0 ≤ M ∧ ∀ x : ℝ, 2 ≤ x → x * exp (-c * √(log x)) ≤ M * x / log x ^ A := by
  obtain ⟨M, hM₀, hM⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le_of_le (2 * A) hc
    (sqrt_pos.2 (log_pos one_lt_two))
  refine ⟨M, hM₀, fun x hx ↦ ?_⟩
  have hL : 0 < log x := log_pos (by linarith)
  have hpow : √(log x) ^ (2 * A) = log x ^ A := by
    rw [sqrt_eq_rpow, ← rpow_mul hL.le]
    ring_nf
  have h := hM (√(log x)) (sqrt_le_sqrt (log_le_log two_pos hx))
  rw [hpow] at h
  rw [le_div_iff₀ (rpow_pos_of_pos hL A), neg_mul]
  calc
    x * exp (-(c * √(log x))) * log x ^ A = x * (log x ^ A * exp (-(c * √(log x)))) := by ring
    _ ≤ x * M := by gcongr
    _ = M * x := mul_comm _ _

/-- If `0 < y ≤ (log x)^B` with `B ≥ 0` and `x > 1`, then `log y ≤ 2 B √(log x)`. -/
theorem log_le_two_mul_mul_sqrt_log_of_le_rpow {y B x : ℝ} (hB : 0 ≤ B) (hx : 1 < x)
    (hy : 0 < y) (hyx : y ≤ log x ^ B) : log y ≤ 2 * B * √(log x) := by
  have hL : 0 < log x := log_pos hx
  calc
    log y ≤ log (log x ^ B) := log_le_log hy hyx
    _ = B * log (log x) := log_rpow hL B
    _ ≤ B * (log x ^ (1 / 2 : ℝ) / (1 / 2)) :=
      mul_le_mul_of_nonneg_left (log_le_rpow_div hL.le (by norm_num)) hB
    _ = 2 * B * √(log x) := by
      rw [← sqrt_eq_rpow]
      ring

end Real
