/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.DiagonalQuadratic
import TauCeti.Analysis.Optimization.GradientDescent.StrongConvex

/-!
# Examples: gradient descent on a quadratic with condition number four

The quadratic `q x = (x₀ ^ 2 + 4 * x₁ ^ 2) / 2` on the Euclidean plane
(`TauCeti.euclideanDiagonalQuadratic ![1, 4]`) is `1`-strongly convex and `4`-smooth, with gradient
`(x₀, 4 * x₁)` and minimizer `0`. Gradient descent with step size `η` multiplies the two
coordinates by `1 - η` and `1 - 4 * η` (`TauCeti.gradientDescent_euclideanDiagonalQuadratic`).
This file checks the rates of gradient descent on it at three step sizes:

* `η = 2 / 5 = 2 / (μ + K)`: the factors are `3 / 5` and `-3 / 5`, so the distance to the
  minimizer is multiplied by exactly `3 / 5 = (κ - 1) / (κ + 1)` at each step, and
  `TauCeti.gradientDescent_strongConvex_norm_rate` is attained;
* `η = 1 / 4 = 1 / K`: the factors are `3 / 4` and `0`, and
  `StrongConvexOn.apply_gradientDescent_rate` gives the objective factor
  `3 / 4 = 1 - 1 / κ`;
* `η = 1 / 2 = 2 / K`: the factors are `1 / 2` and `-1`, so when `x₀ 1 ≠ 0` the second
  coordinate oscillates and the gradients do not tend to `0`. The step bound `η * K < 2` of
  `TauCeti.tendsto_gradient_gradientDescent` cannot be relaxed to `η * K ≤ 2`.

All declarations are in the namespace `TauCeti.Examples.GradientDescent`.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.15.
-/

public section

open Filter Topology
open scoped NNReal Gradient

namespace TauCeti.Examples.GradientDescent

/-- `(x₀ ^ 2 + 4 * x₁ ^ 2) / 2` is `1`-strongly convex. -/
theorem strongConvexOn_euclideanDiagonalQuadratic_one_four :
    StrongConvexOn Set.univ 1 (euclideanDiagonalQuadratic ![(1 : ℝ), 4]) :=
  strongConvexOn_euclideanDiagonalQuadratic fun i ↦ by fin_cases i <;> norm_num

/-- `(x₀ ^ 2 + 4 * x₁ ^ 2) / 2` is `4`-smooth. -/
theorem lipschitzSmoothWith_euclideanDiagonalQuadratic_one_four :
    LipschitzSmoothWith ℝ 4 (euclideanDiagonalQuadratic ![(1 : ℝ), 4]) :=
  lipschitzSmoothWith_euclideanDiagonalQuadratic fun i ↦ by fin_cases i <;> norm_num

/-! ### The step `2 / (μ + K) = 2 / 5` -/

/-- At the step `2 / 5` the distance rate has factor `(κ - 1) / (κ + 1) = 3 / 5`. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖gradientDescent (euclideanDiagonalQuadratic ![1, 4]) (2 / 5) x₀ k‖ ≤ (3 / 5) ^ k * ‖x₀‖ := by
  have h := gradientDescent_strongConvex_norm_rate (μ := 1) (K := 4) zero_le_one (by norm_num)
    (by norm_num) strongConvexOn_euclideanDiagonalQuadratic_one_four
    lipschitzSmoothWith_euclideanDiagonalQuadratic_one_four
    (euclideanDiagonalQuadratic_zero_le fun i ↦ by fin_cases i <;> norm_num) x₀ k
  norm_num at h
  exact h

/-- At the step `2 / 5` both coordinates are multiplied by `± 3 / 5`, so the distance rate is
attained. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖gradientDescent (euclideanDiagonalQuadratic ![1, 4]) (2 / 5) x₀ k‖ = (3 / 5) ^ k * ‖x₀‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [gradientDescent_euclideanDiagonalQuadratic, mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have h₀ : (1 - 2 / 5 * 1 : ℝ) = 3 / 5 := by norm_num
  have h₁ : (1 - 2 / 5 * 4 : ℝ) = -(3 / 5) := by norm_num
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h₀, h₁, mul_pow, pow_right_comm _ k 2, neg_sq]
  ring

/-! ### The step `1 / K = 1 / 4` -/

/-- At the step `1 / 4` the coordinates are multiplied by `3 / 4` and `0`. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    gradientStep (euclideanDiagonalQuadratic ![1, 4]) (1 / 4) x = !₂[3 / 4 * x 0, 0] := by
  rw [gradientStep_euclideanDiagonalQuadratic]
  ext i
  fin_cases i
  · simp
    norm_num
  · simp

/-- At the step `1 / 4` the objective rate has factor `1 - 1 / κ = 3 / 4`. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    euclideanDiagonalQuadratic ![1, 4]
        (gradientDescent (euclideanDiagonalQuadratic ![1, 4]) (1 / 4) x₀ k) ≤
      (3 / 4) ^ k * euclideanDiagonalQuadratic ![1, 4] x₀ := by
  have h := strongConvexOn_euclideanDiagonalQuadratic_one_four.apply_gradientDescent_rate
    lipschitzSmoothWith_euclideanDiagonalQuadratic_one_four
    (euclideanDiagonalQuadratic_zero_le fun i ↦ by fin_cases i <;> norm_num) x₀ k
  norm_num at h
  exact h

/-! ### The step `2 / K = 1 / 2` -/

/-- At the step `1 / 2 = 2 / K` the second coordinate changes sign at every step, so the
gradients along gradient descent do not tend to `0` unless `x₀` lies on the first axis. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) (hx : x₀ 1 ≠ 0) :
    ¬ Tendsto (fun k ↦ ∇ (euclideanDiagonalQuadratic ![1, 4])
      (gradientDescent (euclideanDiagonalQuadratic ![1, 4]) (1 / 2) x₀ k)) atTop (𝓝 0) := by
  intro h
  have hpos : 0 < 4 * |x₀ 1| := by positivity
  obtain ⟨k, hk⟩ := ((tendsto_zero_iff_norm_tendsto_zero.1 h).eventually
    (gt_mem_nhds hpos)).exists
  refine (hk.trans_le' ?_).false
  have hle := PiLp.norm_apply_le (∇ (euclideanDiagonalQuadratic ![1, 4])
    (gradientDescent (euclideanDiagonalQuadratic ![1, 4]) (1 / 2) x₀ k)) 1
  rw [gradient_euclideanDiagonalQuadratic, gradientDescent_euclideanDiagonalQuadratic] at hle ⊢
  refine le_trans (le_of_eq ?_) hle
  norm_num [abs_mul, abs_pow]

end TauCeti.Examples.GradientDescent
