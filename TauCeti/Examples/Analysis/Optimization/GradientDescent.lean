/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.GradientDescent.StrongConvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Strong.InnerProductSpace

/-!
# Examples: gradient descent on a quadratic with condition number four

The quadratic `q x = (x₀ ^ 2 + 4 * x₁ ^ 2) / 2` on the Euclidean plane
(`TauCeti.Examples.GradientDescent.quad`) is `1`-strongly convex and `4`-smooth, with gradient
`(x₀, 4 * x₁)` and minimizer `0`. Gradient descent with step size `η` multiplies the two
coordinates by `1 - η` and `1 - 4 * η` (`TauCeti.Examples.GradientDescent.gradientDescent_quad`).
This file checks the rates of gradient descent on it at three step sizes:

* `η = 2 / 5 = 2 / (μ + K)`: the factors are `3 / 5` and `-3 / 5`, so the distance to the
  minimizer is multiplied by exactly `3 / 5 = (κ - 1) / (κ + 1)` at each step, and
  `TauCeti.gradientDescent_strongConvex_norm_rate` is attained;
* `η = 1 / 4 = 1 / K`: the factors are `3 / 4` and `0`, and
  `TauCeti.gradientDescent_strongConvex_apply_rate` gives the objective factor
  `3 / 4 = 1 - 1 / κ`;
* `η = 1 / 2 = 2 / K`: the factors are `1 / 2` and `-1`, so the second coordinate oscillates and
  the gradients do not tend to `0`. The step bound `η * K < 2` of
  `TauCeti.tendsto_gradient_gradientDescent` cannot be relaxed to `η * K ≤ 2`.

All declarations are in the namespace `TauCeti.Examples.GradientDescent`.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.15.
-/

public section

open Filter Topology
open scoped NNReal Gradient

namespace TauCeti.Examples.GradientDescent

/-- The quadratic `(x₀ ^ 2 + 4 * x₁ ^ 2) / 2` on the Euclidean plane. -/
noncomputable def quad (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 ^ 2 + 4 * x 1 ^ 2) / 2

theorem quad_apply (x : EuclideanSpace ℝ (Fin 2)) : quad x = (x 0 ^ 2 + 4 * x 1 ^ 2) / 2 :=
  (rfl)

/-- The gradient of `quad` at `x` is `(x₀, 4 * x₁)`. -/
theorem hasGradientAt_quad (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt quad !₂[x 0, 4 * x 1] x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  convert ((h0.pow 2).add ((h1.pow 2).const_mul 4)).const_mul (1 / 2) using 1
  · funext y
    simp [quad]
    ring
  · ext v
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead, Matrix.vecTail]
    ring

theorem gradient_quad (x : EuclideanSpace ℝ (Fin 2)) : ∇ quad x = !₂[x 0, 4 * x 1] :=
  (hasGradientAt_quad x).gradient

/-- `quad` is nonnegative, so `0` is a minimizer. -/
theorem quad_zero_le (y : EuclideanSpace ℝ (Fin 2)) : quad 0 ≤ quad y := by
  rw [show quad 0 = 0 by simp [quad_apply], quad_apply]
  positivity

/-- A gradient step of size `η` multiplies the coordinates by `1 - η` and `1 - 4 * η`. -/
theorem gradientStep_quad (η : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradientStep quad η x = !₂[(1 - η) * x 0, (1 - 4 * η) * x 1] := by
  rw [gradientStep_def, gradient_quad]
  ext i
  fin_cases i <;> simp <;> ring

/-- The iterates of gradient descent with step size `η` on `quad`. -/
theorem gradientDescent_quad (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    gradientDescent quad η x₀ k = !₂[(1 - η) ^ k * x₀ 0, (1 - 4 * η) ^ k * x₀ 1] := by
  induction k with
  | zero =>
    ext i
    fin_cases i <;> simp
  | succ k ih =>
    rw [gradientDescent_succ, ih, gradientStep_quad]
    ext i
    fin_cases i <;> simp [pow_succ] <;> ring

/-- `quad` is `1`-strongly convex: `quad x - ‖x‖ ^ 2 / 2 = 3 / 2 * x₁ ^ 2` is convex. -/
theorem strongConvexOn_quad : StrongConvexOn Set.univ 1 quad := by
  rw [strongConvexOn_iff_convex]
  have h : (fun x ↦ quad x - 1 / (2 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ (3 / 2 : ℝ) • (fun t : ℝ ↦ t ^ 2) (EuclideanSpace.proj (𝕜 := ℝ) 1 x) := by
    funext x
    simp [quad_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ring
  rw [h]
  exact ((Even.convexOn_pow even_two).comp_linearMap
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)).smul
    (by norm_num)

/-- `quad` is `4`-smooth: its gradient `(x₀, 4 * x₁)` is `4`-Lipschitz. -/
theorem lipschitzSmoothWith_quad : LipschitzSmoothWith ℝ 4 quad := by
  refine .of_lipschitzWith_gradient (fun x ↦ (hasGradientAt_quad x).differentiableAt)
    (lipschitzWith_iff_norm_sub_le.2 fun x y ↦ ?_)
  rw [gradient_quad, gradient_quad]
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp [Fin.sum_univ_two]
  nlinarith [sq_nonneg (x 0 - y 0)]

/-! ### The step `2 / (μ + K) = 2 / 5` -/

/-- At the step `2 / 5` the distance rate has factor `(κ - 1) / (κ + 1) = 3 / 5`. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖gradientDescent quad (2 / 5) x₀ k‖ ≤ (3 / 5) ^ k * ‖x₀‖ := by
  have h := gradientDescent_strongConvex_norm_rate (μ := 1) (K := 4) zero_le_one (by norm_num)
    (by norm_num) strongConvexOn_quad lipschitzSmoothWith_quad quad_zero_le x₀ k
  norm_num at h
  exact h

/-- At the step `2 / 5` both coordinates are multiplied by `± 3 / 5`, so the distance rate is
attained. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    ‖gradientDescent quad (2 / 5) x₀ k‖ = (3 / 5) ^ k * ‖x₀‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [gradientDescent_quad, mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have h₀ : (1 - 2 / 5 : ℝ) = 3 / 5 := by norm_num
  have h₁ : (1 - 4 * (2 / 5) : ℝ) = -(3 / 5) := by norm_num
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, h₀, h₁, mul_pow, pow_right_comm _ k 2, neg_sq]
  ring

/-! ### The step `1 / K = 1 / 4` -/

/-- At the step `1 / 4` the coordinates are multiplied by `3 / 4` and `0`. -/
example (x : EuclideanSpace ℝ (Fin 2)) :
    gradientStep quad (1 / 4) x = !₂[3 / 4 * x 0, 0] := by
  rw [gradientStep_quad]
  norm_num

/-- At the step `1 / 4` the objective rate has factor `1 - 1 / κ = 3 / 4`. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) :
    quad (gradientDescent quad (1 / 4) x₀ k) ≤ (3 / 4) ^ k * quad x₀ := by
  have h := gradientDescent_strongConvex_apply_rate (μ := 1) (K := 4) strongConvexOn_quad
    lipschitzSmoothWith_quad quad_zero_le x₀ k
  have h0 : quad 0 = 0 := by simp [quad_apply]
  norm_num [h0] at h
  exact h

/-! ### The step `2 / K = 1 / 2` -/

/-- At the step `1 / 2 = 2 / K` the second coordinate changes sign at every step, so the
gradients along gradient descent do not tend to `0` unless `x₀` lies on the first axis. -/
example (x₀ : EuclideanSpace ℝ (Fin 2)) (hx : x₀ 1 ≠ 0) :
    ¬ Tendsto (fun k ↦ ∇ quad (gradientDescent quad (1 / 2) x₀ k)) atTop (𝓝 0) := by
  intro h
  have hpos : 0 < 4 * |x₀ 1| := by positivity
  obtain ⟨k, hk⟩ := ((tendsto_zero_iff_norm_tendsto_zero.1 h).eventually
    (gt_mem_nhds hpos)).exists
  refine (hk.trans_le' ?_).false
  have hle := PiLp.norm_apply_le (∇ quad (gradientDescent quad (1 / 2) x₀ k)) 1
  rw [gradient_quad, gradientDescent_quad] at hle ⊢
  refine le_trans (le_of_eq ?_) hle
  norm_num [abs_mul, abs_pow]

end TauCeti.Examples.GradientDescent
