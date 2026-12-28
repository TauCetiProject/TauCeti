/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Data.Real.Truncation
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# The increment of a function minus a truncated linear term

For a bounded function `f : ℝ → E` with a Lipschitz derivative on `[x - 1, x + 1]`, the increment
`f (x + y) - f x - y 1_{|y| ≤ 1} f'(x)`, in which the first-order term is only subtracted for
`|y| ≤ 1`, is quadratic in `y` near `0` and bounded: its norm is at most a constant times `min 1 y²`
(`LipschitzOnWith.norm_sub_sub_truncate_smul_deriv_le`). If moreover `y ↦ f (x + y)` is a.e.
strongly measurable for a Lévy measure, for instance if `f` is continuous, then the increment is
integrable against that measure.
-/

public section

open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

/-- Let `f` be bounded by `C`, and differentiable with `K`-Lipschitz derivative on `[x - 1, x + 1]`.
Then `‖f (x + y) - f x - y 1_{|y| ≤ 1} f'(x)‖ ≤ (K + 2 C) min 1 y²` for all `y`. -/
theorem LipschitzOnWith.norm_sub_sub_truncate_smul_deriv_le {K : ℝ≥0} {C x : ℝ}
    (hK : LipschitzOnWith K (deriv f) (closedBall x 1))
    (hf : ∀ z ∈ closedBall x 1, DifferentiableAt ℝ f z) (hC : ∀ z, ‖f z‖ ≤ C) (y : ℝ) :
    ‖f (x + y) - f x - Real.truncate 1 y • deriv f x‖ ≤ (K + 2 * C) * min 1 (y ^ 2) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hK' : LipschitzOnWith K (fderiv ℝ f) (closedBall x 1) := by
    simpa [Function.comp_def, toSpanSingleton_deriv] using
      (ContinuousLinearMap.toSpanSingletonLIE ℝ E).lipschitzWith.comp_lipschitzOnWith hK
  rcases le_or_gt |y| 1 with hy | hy
  · have h := hK'.norm_sub_sub_fderiv_le hf (convex_closedBall x 1)
      (mem_closedBall_self zero_le_one) (y := x + y) (by simpa [Real.dist_eq] using hy)
    rw [add_sub_cancel_left, fderiv_eq_smul_deriv, Real.norm_eq_abs, sq_abs] at h
    rw [Real.truncate_of_abs_le hy, min_eq_right ((sq_le_one_iff_abs_le_one y).2 hy)]
    nlinarith [sq_nonneg y]
  · rw [Real.truncate_of_lt_abs hy, zero_smul, sub_zero,
      min_eq_left ((one_lt_sq_iff_one_lt_abs y).2 hy).le, mul_one]
    linarith [_root_.norm_sub_le (f (x + y)) (f x), hC (x + y), hC x, K.coe_nonneg]
