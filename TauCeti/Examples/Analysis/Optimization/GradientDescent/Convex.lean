/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.Optimization.GradientDescent.Convex
import TauCeti.Examples.Analysis.Optimization.GradientDescent.Basic

/-!
# Examples: gradient descent on convex smooth functions

These examples check the rate `f (x k) - f x⋆ ≤ ‖x₀ - x⋆‖ ^ 2 / (2 * η * k)` of
`TauCeti.gradientDescent_convex_rate` on three convex smooth functions:

* for the half square `x ^ 2 / 2` on `ℝ` with step `1`, the first iterate is the minimizer `0`, and
  the rate at `k = 1` reads `0 ≤ x₀ ^ 2 / 2`;
* for `K / 2 * ‖x‖ ^ 2 + c` with `0 < K` and step `1 / (2 * K)`, the iterates are
  `(1 / 2) ^ k • x₀`, so the objective gap is `K / 2 * (1 / 4) ^ k * ‖x₀‖ ^ 2`, and the rate bounds
  it by `K * ‖x₀‖ ^ 2 / k` for `k ≥ 1`;
* for the zero function every point is a minimizer and gradient descent stays at `x₀`.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.14.
-/

open Finset Real TauCeti TauCeti.Examples.GradientDescent
open scoped NNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### The half square with step `1` -/

/-- For the half square `x ^ 2 / 2` on `ℝ` with step `1`, the first iterate is the minimizer `0`,
and the rate of gradient descent at `k = 1` and `x⋆ = 0` reads `0 ≤ x₀ ^ 2 / 2`. -/
example (x₀ : ℝ) :
    gradientDescent (fun x : ℝ ↦ x ^ 2 / 2) 1 x₀ 1 = 0 ∧
      (gradientDescent (fun x : ℝ ↦ x ^ 2 / 2) 1 x₀ 1) ^ 2 / 2 - 0 ^ 2 / 2 ≤
        ‖x₀ - 0‖ ^ 2 / (2 * 1 * (1 : ℕ)) := by
  have hf (x : ℝ) : ((1 : ℝ≥0) : ℝ) / 2 * ‖x‖ ^ 2 + 0 = x ^ 2 / 2 := by
    rw [NNReal.coe_one, Real.norm_eq_abs, sq_abs]
    ring
  have h := gradientDescent_convex_rate (lipschitzSmoothWith_mul_norm_sq_add 1 0)
    (convexOn_mul_norm_sq_add convex_univ zero_le_one 0) one_pos (by norm_num) (x₀ := x₀)
    (u := 0) le_rfl (fun _ _ ↦ Set.mem_univ _) (Set.mem_univ _)
  have h1 := gradientDescent_mul_norm_sq_add (1 : ℝ≥0) 0 1 x₀ 1
  simp only [hf] at h h1
  refine ⟨?_, h⟩
  rw [h1]
  norm_num

/-! ### The step `1 / (2 * K)` -/

/-- At the step `1 / (2 * K)` the iterates on `K / 2 * ‖x‖ ^ 2 + c` are `(1 / 2) ^ k • x₀`. -/
example {K : ℝ} (hK : K ≠ 0) (c : ℝ) (x₀ : E) (k : ℕ) :
    gradientDescent (fun x : E ↦ K / 2 * ‖x‖ ^ 2 + c) (2 * K)⁻¹ x₀ k = (1 / 2 : ℝ) ^ k • x₀ := by
  rw [gradientDescent_mul_norm_sq_add]
  congr 2
  field_simp
  ring

/-- At the step `1 / (2 * K)` the objective gap of `K / 2 * ‖x‖ ^ 2 + c` after `k` steps is
`K / 2 * (1 / 4) ^ k * ‖x₀‖ ^ 2`, and the rate of gradient descent bounds it by
`K * ‖x₀‖ ^ 2 / k` for `k ≥ 1`. -/
example {K : ℝ≥0} (hK : 0 < K) (c : ℝ) (x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    let f : E → ℝ := fun x ↦ K / 2 * ‖x‖ ^ 2 + c
    f (gradientDescent f (2 * K : ℝ)⁻¹ x₀ k) - f 0 = K / 2 * (1 / 4 : ℝ) ^ k * ‖x₀‖ ^ 2 ∧
      f (gradientDescent f (2 * K : ℝ)⁻¹ x₀ k) - f 0 ≤ K * ‖x₀‖ ^ 2 / k := by
  intro f
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  refine ⟨?_, ?_⟩
  · simp only [f, gradientDescent_mul_norm_sq_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      norm_zero]
    rw [show (1 - (2 * (K : ℝ))⁻¹ * K) = 1 / 2 by field_simp; ring, ← pow_mul, mul_comm k 2,
      pow_mul]
    ring
  · have h := gradientDescent_convex_rate (lipschitzSmoothWith_mul_norm_sq_add K c)
      (convexOn_mul_norm_sq_add convex_univ K.coe_nonneg c) (η := (2 * K : ℝ)⁻¹) (by positivity)
      (by field_simp; norm_num) (x₀ := x₀) (u := 0) hk (fun _ _ ↦ Set.mem_univ _)
      (Set.mem_univ _)
    refine h.trans_eq ?_
    rw [sub_zero]
    field_simp

/-! ### The zero function -/

/-- For the zero function every point is a minimizer, and gradient descent stays at `x₀` for
every step size. -/
example (η : ℝ) (x₀ : E) (k : ℕ) :
    (∀ u : E, IsMinOn (fun _ : E ↦ (0 : ℝ)) Set.univ u) ∧
      gradientDescent (fun _ : E ↦ (0 : ℝ)) η x₀ k = x₀ := by
  refine ⟨fun u ↦ isMinOn_const, ?_⟩
  induction k with
  | zero => exact gradientDescent_zero _ _ _
  | succ k ih =>
    rw [gradientDescent_succ, ih, gradientStep_def, show ∇ (fun _ : E ↦ (0 : ℝ)) x₀ = 0 from
      gradient_const x₀ 0, smul_zero, sub_zero]
