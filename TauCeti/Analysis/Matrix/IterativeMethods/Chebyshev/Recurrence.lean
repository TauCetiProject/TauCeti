/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Algebra.Polynomial.DivX

/-!
# Three-term Chebyshev iteration

The polynomial definition of `Matrix.chebyshevIterate` can be evaluated without forming
any polynomial in the matrix. Start with a Richardson step, then use the two most recent
iterates and the current residual. No assumption on the matrix is needed.

For a positive interval the weights decrease strictly. The limiting coefficients are the
momentum and step size of Polyak's heavy-ball method.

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
  let q := (√β - √α) / (√β + √α)
  let σ := (β + α) / (β - α)
  have hβ := hα.trans_lt hαβ
  have hsub := sub_pos.mpr (Real.sqrt_lt_sqrt hα hαβ)
  have hq : 0 < q := div_pos hsub (by positivity)
  have hs : σ = (q + q⁻¹) / 2 := by
    dsimp [σ, q]
    field_simp [(sub_pos.mpr hαβ).ne']
    linear_combination (β * (-4)) * Real.sq_sqrt hα + (4 * α) * Real.sq_sqrt hβ.le
  have hT (n : ℕ) : 2 * q ^ n * (Chebyshev.T ℝ n).eval σ = 1 + (q ^ 2) ^ n := by
    rw [hs, ← Real.cosh_log hq, Chebyshev.T_real_cosh, Int.cast_natCast, ← Real.log_pow,
      Real.cosh_eq, Real.exp_neg, Real.exp_log (pow_pos hq n), pow_right_comm]
    field_simp
    ring
  have hσ : 2 * q * σ = 1 + q ^ 2 := by rw [hs]; field_simp; ring
  change 2 * σ * (Chebyshev.T ℝ k).eval σ / (Chebyshev.T ℝ (↑(k + 1 : ℕ))).eval σ =
    (1 + q ^ 2) * (1 + (q ^ 2) ^ k) / (1 + (q ^ 2) ^ (k + 1))
  rw [← mul_div_mul_left _ _ (show 2 * q ^ (k + 1) ≠ 0 by positivity), hT,
    ← hT k, ← hσ, pow_succ]
  ring

/-- On a strictly positive interval, the weights decrease strictly with each step. -/
theorem strictAnti_chebyshevIterationWeight (hα : 0 < α) (hαβ : α < β) :
    StrictAnti (chebyshevIterationWeight α β) := by
  let r := ((√β - √α) / (√β + √α)) ^ 2
  have hq := sub_pos.mpr (Real.sqrt_lt_sqrt hα.le hαβ)
  have hr : 0 < r := by positivity
  have hl : r < 1 := pow_lt_one₀ (by positivity)
    ((div_lt_one (by positivity)).mpr (by linarith [Real.sqrt_pos.mpr hα])) (by decide)
  apply strictAnti_nat_of_succ_lt
  intro k
  rw [chebyshevIterationWeight_eq hα.le hαβ, chebyshevIterationWeight_eq hα.le hαβ]
  change (1 + r) * (1 + r ^ (k + 1)) / (1 + r ^ (k + 1 + 1)) <
    (1 + r) * (1 + r ^ k) / (1 + r ^ (k + 1))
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
  have hl : r < 1 := by
    dsimp [r]
    rw [div_pow, div_lt_one (by positivity)]
    nlinarith [mul_pos (Real.sqrt_pos.mpr (hα.trans hαβ)) (Real.sqrt_pos.mpr hα)]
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
  let σ := (β + α) / (β - α)
  let T (n : ℕ) (x : ℝ) := (Chebyshev.T ℝ n).eval x
  have hT (n : ℕ) : T n σ ≠ 0 := (one_pos.trans_le (one_le_eval_T_add_div_sub hα hαβ n)).ne'
  have he (x : ℝ) : T (k + 2) x = 2 * x * T (k + 1) x - T k x := by
    simp only [T, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Chebyshev.T_add_two, eval_sub,
      eval_mul, eval_ofNat, eval_X]
  have hw : chebyshevIterationWeight α β (k + 1) - 1 = T k σ / T (k + 2) σ := by
    change 2 * σ * T (k + 1) σ / T (k + 2) σ - 1 = _
    rw [div_sub_one (hT _), he]
    ring
  apply Polynomial.funext
  intro t
  simp only [eval_sub, eval_mul, eval_C, eval_one, eval_X, eval_chebyshevResidual, hw]
  let u := σ - 2 / (β - α) * t
  have hu : u = σ * (1 - 2 / (α + β) * t) := by
    have hβ := hα.trans_lt hαβ
    dsimp [u, σ]
    field_simp [(sub_pos.mpr hαβ).ne']
    ring
  change (T (k + 2) σ)⁻¹ * T (k + 2) u =
    2 * σ * T (k + 1) σ / T (k + 2) σ * (1 - 2 / (α + β) * t) *
      ((T (k + 1) σ)⁻¹ * T (k + 1) u) - T k σ / T (k + 2) σ * ((T k σ)⁻¹ * T k u)
  rw [he u]
  field_simp [hT]
  rw [hu]
  ring

end TauCeti

namespace Matrix

open TauCeti

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [Ring R] [Algebra ℝ R]
  (A : Matrix ι ι R) (b x₀ : ι → R) {α β : ℝ}

/-- The first Chebyshev iterate is a Richardson step with step size `2 / (α + β)`. -/
theorem chebyshevIterate_one (hαβ : α ≠ β) :
    chebyshevIterate A b α β 1 x₀ = x₀ + (2 / (α + β)) • (b - A *ᵥ x₀) := by
  have hd (s t : ℝ) : (C s - C t * X).divX = -C t := by
    ext n
    rcases n with _ | n <;> simp [coeff_divX, coeff_C]
  have h : -(chebyshevResidual α β 1).divX = C (2 / (α + β)) := by
    rw [chebyshevResidual_def, Nat.cast_one, Chebyshev.T_one, eval_X, X_comp, divX_C_mul, hd,
      mul_neg, neg_neg, ← map_mul, inv_div, div_mul_div_comm, mul_comm (β - α), add_comm β]
    congr 1
    rw [mul_div_mul_right _ _ (sub_ne_zero.mpr hαβ.symm)]
  rw [chebyshevIterate_def, h, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]

/-- **Three-term Chebyshev iteration.** Use the last two iterates and one new residual
to advance the iteration, whether or not the system has a solution. -/
theorem chebyshevIterate_add_two (hα : 0 ≤ α) (hαβ : α < β) (k : ℕ) :
    let w := chebyshevIterationWeight α β (k + 1)
    let x := chebyshevIterate A b α β (k + 1) x₀
    chebyshevIterate A b α β (k + 2) x₀ =
      x + (w - 1) • (x - chebyshevIterate A b α β k x₀) +
        (w * (2 / (α + β))) • (b - A *ᵥ x) := by
  let Q (n : ℕ) := -(chebyshevResidual α β n).divX
  let w := chebyshevIterationWeight α β (k + 1)
  have h (n : ℕ) : chebyshevResidual α β n = 1 - Q n * X :=
    (one_sub_neg_divX_mul_X (eval_zero_chebyshevResidual hα hαβ n)).symm
  have hQ : Q (k + 2) = Q (k + 1) + C (w - 1) * (Q (k + 1) - Q k) +
      C (w * (2 / (α + β))) * (1 - X * Q (k + 1)) := by
    have he := chebyshevResidual_add_two hα hαβ k
    dsimp only at he
    rw [h, h, h, map_sub, map_one] at he
    rw [map_sub, map_one, map_mul]
    apply mul_right_cancel₀ (X_ne_zero (R := ℝ))
    linear_combination -he
  dsimp only [Q, w] at hQ
  simp only [chebyshevIterate_def, hQ, map_add, map_sub, map_mul, map_one, aeval_X, aeval_C,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, add_mulVec, sub_mulVec,
    smul_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add]
  module

end Matrix
