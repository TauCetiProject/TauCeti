/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ShiftedResidual
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev iteration weights and the shifted residual recurrence

Normalizing each shifted Chebyshev polynomial to take the value one at zero changes
the coefficients of the three-term recurrence. `TauCeti.chebyshevResidual_add_two`
expresses them in terms of `TauCeti.chebyshevIterationWeight`. On a strictly positive
interval these weights decrease to one plus the heavy-ball momentum coefficient.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003,
  §12.3.2, equations (12.6)–(12.9) and Algorithm 12.1, pp. 397–399.
-/

public section

open Polynomial Filter
open scoped Topology

namespace TauCeti

/-- Weight in the Chebyshev iteration from step `k` to step `k + 1`, used for `1 ≤ k`.
The first step uses the unweighted step size `2 / (α + β)`. -/
noncomputable def chebyshevIterationWeight (α β : ℝ) (k : ℕ) : ℝ :=
  let σ := (β + α) / (β - α)
  2 * σ * (Chebyshev.T ℝ k).eval σ / (Chebyshev.T ℝ (k + 1)).eval σ

/-- The iteration weight as a ratio of consecutive Chebyshev values. -/
theorem chebyshevIterationWeight_def (α β : ℝ) (k : ℕ) :
    let σ := (β + α) / (β - α)
    chebyshevIterationWeight α β k =
      2 * σ * (Chebyshev.T ℝ k).eval σ / (Chebyshev.T ℝ (k + 1)).eval σ :=
  (rfl)

variable {α β : ℝ}

/-- Closed form of the iteration weights. The formula also holds when `α = 0`,
in which case every weight is two. -/
theorem chebyshevIterationWeight_eq (hα : 0 ≤ α) (hαβ : α < β) (k : ℕ) :
    let r := ((√β - √α) / (√β + √α)) ^ 2
    chebyshevIterationWeight α β k = (1 + r) * (1 + r ^ k) / (1 + r ^ (k + 1)) := by
  dsimp only
  rw [chebyshevIterationWeight_def, ← Int.natCast_add_one]
  set q := (√β - √α) / (√β + √α)
  set σ := (β + α) / (β - α)
  have hβ := hα.trans_lt hαβ
  have hsub := sub_pos.mpr (Real.sqrt_lt_sqrt hα hαβ)
  have hq : 0 < q := div_pos hsub (by positivity)
  have hs : σ = (q + q⁻¹) / 2 := by
    dsimp [σ, q]
    field_simp [(sub_pos.mpr hαβ).ne']
    linear_combination (β * (-4)) * Real.sq_sqrt hα + (4 * α) * Real.sq_sqrt hβ.le
  have hT (n : ℕ) : 2 * q ^ n * (Chebyshev.T ℝ n).eval σ = 1 + (q ^ 2) ^ n := by
    rw [hs, ← Real.cosh_log hq, Chebyshev.T_real_cosh]
    simp only [Int.cast_natCast]
    rw [← Real.log_pow, Real.cosh_log (pow_pos hq n), pow_right_comm]
    field_simp
    ring
  have hσ : 2 * q * σ = 1 + q ^ 2 := by
    simpa only [pow_one, Nat.cast_one, Chebyshev.T_one, eval_X] using hT 1
  rw [← mul_div_mul_left _ _ (show 2 * q ^ (k + 1) ≠ 0 by positivity), hT,
    ← hT k, ← hσ, pow_succ]
  ring

/-- The initial weight is two, including when the lower endpoint is zero. -/
@[simp]
theorem chebyshevIterationWeight_zero (hα : 0 ≤ α) (hαβ : α < β) :
    chebyshevIterationWeight α β 0 = 2 := by
  simp only [chebyshevIterationWeight_eq hα hαβ, pow_zero, zero_add, pow_one]
  rw [mul_div_cancel_left₀ _ (by positivity), one_add_one_eq_two]

private theorem sq_chebyshevFactor_lt_one (hα : 0 < α) (hαβ : α < β) :
    ((√β - √α) / (√β + √α)) ^ 2 < 1 := by
  have hq := sub_pos.mpr (Real.sqrt_lt_sqrt hα.le hαβ)
  exact pow_lt_one₀ (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith [Real.sqrt_pos.mpr hα])) (by decide)

/-- On a strictly positive interval, the weights decrease strictly with each step. -/
theorem strictAnti_chebyshevIterationWeight (hα : 0 < α) (hαβ : α < β) :
    StrictAnti (chebyshevIterationWeight α β) := by
  apply strictAnti_nat_of_succ_lt
  intro k
  rw [chebyshevIterationWeight_eq hα.le hαβ, chebyshevIterationWeight_eq hα.le hαβ]
  set r := ((√β - √α) / (√β + √α)) ^ 2
  have hq := sub_pos.mpr (Real.sqrt_lt_sqrt hα.le hαβ)
  have hr : 0 < r := by positivity
  have hl : r < 1 := sq_chebyshevFactor_lt_one hα hαβ
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← sub_pos, pow_succ _ (k + 1), pow_succ]
  convert mul_pos (mul_pos (show 0 < 1 + r by positivity) (pow_pos hr k))
    (pow_pos (sub_pos.mpr hl) 2) using 1
  ring

/-- The limiting momentum coefficient is the square of the Chebyshev convergence factor. -/
theorem tendsto_chebyshevIterationWeight (hα : 0 ≤ α) (hαβ : α < β) :
    Tendsto (chebyshevIterationWeight α β) atTop (𝓝 (1 + ((√β - √α) / (√β + √α)) ^ 2)) := by
  rw [funext (chebyshevIterationWeight_eq hα hαβ)]
  rcases hα.eq_or_lt with rfl | hα
  · simp [div_self (Real.sqrt_pos.mpr hαβ).ne']
  let r := ((√β - √α) / (√β + √α)) ^ 2
  have hl : r < 1 := sq_chebyshevFactor_lt_one hα hαβ
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) hl
  have h := ((ht.const_add 1).const_mul (1 + r)).div
    ((ht.mul_const r).const_add 1) (by simp)
  simpa [Pi.div_def, pow_succ, r] using h

/-- The effective step size tends to Polyak's heavy-ball step. -/
theorem tendsto_chebyshevIterationWeight_mul (hα : 0 ≤ α) (hαβ : α < β) :
    Tendsto (fun k ↦ chebyshevIterationWeight α β k * (2 / (α + β))) atTop
      (𝓝 (4 / (√β + √α) ^ 2)) := by
  have hβ := hα.trans_lt hαβ
  convert (tendsto_chebyshevIterationWeight hα hαβ).mul_const (2 / (α + β)) using 2
  field_simp
  nlinarith [Real.sq_sqrt hα, Real.sq_sqrt hβ.le]

/-- The shifted residuals satisfy the Chebyshev recurrence with the normalization
at zero absorbed into the iteration weight. -/
theorem chebyshevResidual_add_two (hα : 0 ≤ α) (hαβ : α < β) (k : ℕ) :
    let w := chebyshevIterationWeight α β (k + 1)
    chebyshevResidual α β (k + 2) =
      C w * (1 - C (2 / (α + β)) * X) * chebyshevResidual α β (k + 1) -
        C (w - 1) * chebyshevResidual α β k := by
  dsimp only
  let σ := (β + α) / (β - α)
  let T (n : ℕ) (x : ℝ) := (Chebyshev.T ℝ n).eval x
  have hT (n : ℕ) : T n σ ≠ 0 := (one_pos.trans_le (one_le_eval_T_add_div_sub hα hαβ n)).ne'
  have he (x : ℝ) : T (k + 2) x = 2 * x * T (k + 1) x - T k x := by
    simp only [T, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Chebyshev.T_add_two, eval_sub,
      eval_mul, eval_ofNat, eval_X]
  have hweight : chebyshevIterationWeight α β (k + 1) =
      2 * σ * T (k + 1) σ / T (k + 2) σ := by
    dsimp only [T, σ]
    rw [chebyshevIterationWeight_def, ← Int.natCast_add_one]
  have hw : chebyshevIterationWeight α β (k + 1) - 1 = T k σ / T (k + 2) σ := by
    rw [hweight, div_sub_one (hT _), he]
    ring
  apply Polynomial.funext
  intro t
  let u := σ - 2 / (β - α) * t
  have hev (n : ℕ) : (chebyshevResidual α β n).eval t = (T n σ)⁻¹ * T n u := by
    dsimp only [T, u, σ]
    exact eval_chebyshevResidual α β n t
  have hu : u = σ * (1 - 2 / (α + β) * t) := by
    have hβ := hα.trans_lt hαβ
    dsimp [u, σ]
    field_simp [(sub_pos.mpr hαβ).ne']
    ring
  simp only [eval_sub, eval_mul, eval_C, eval_one, eval_X, hev, hw]
  rw [hweight, he u]
  field_simp [hT]
  rw [hu]
  ring

end TauCeti
