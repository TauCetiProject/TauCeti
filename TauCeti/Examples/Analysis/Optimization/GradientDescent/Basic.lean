/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.GradientDescent.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Examples: gradient descent on smooth functions

Gradient descent with step size `η` on the quadratic `K / 2 * ‖x‖ ^ 2 + c` multiplies the
current point by `1 - η * K`, so its iterates are `(1 - η * K) ^ k • x₀`
(`TauCeti.Examples.GradientDescent.gradientDescent_mul_norm_sq_add`). This file uses this closed
form, and the cosine, to check the bounds of gradient descent on smooth functions that are not
assumed convex:

* at the step `η = 1 / K` the first step reaches the minimizer `0`, and the bound
  `∑_{i < k} ‖∇ f (x i)‖ ^ 2 ≤ 2 * (f x₀ - m) / η` of
  `TauCeti.gradientDescent_sum_norm_gradient_sq_le` is an equality for every `k ≥ 1`; for the
  half square `x ^ 2 / 2` on `ℝ` and `η = 1` it reads `x₀ ^ 2 ≤ 2 * (x₀ ^ 2 / 2)`;
* at the step `η = 2 / K` the iterates are `(-1) ^ k • x₀`, so the gradients do not tend to `0`
  when `x₀ ≠ 0`: the condition `η * K < 2` of `TauCeti.tendsto_gradient_gradientDescent` cannot be
  relaxed to `η * K ≤ 2`;
* the cosine is `1`-smooth and bounded below by `-1`, so gradient descent with unit step, which is
  `x ↦ x + sin x`, satisfies `∑_{i < k} sin (x i) ^ 2 ≤ 2 * (cos x₀ + 1)`.

All declarations are in the namespace `TauCeti.Examples.GradientDescent`.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, (1.2.20)–(1.2.22).
-/

public section

open Filter Finset Topology Real
open scoped NNReal Gradient

namespace TauCeti.Examples.GradientDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The quadratic `K / 2 * ‖x‖ ^ 2 + c` is `K`-smooth: its gradient `K • x` is `K`-Lipschitz. -/
theorem lipschitzSmoothWith_mul_norm_sq_add (K : ℝ≥0) (c : ℝ) :
    LipschitzSmoothWith ℝ K fun x : E ↦ K / 2 * ‖x‖ ^ 2 + c := by
  refine .of_lipschitzWith_gradient
    (fun x ↦ (hasGradientAt_mul_norm_sq_add (K : ℝ) c x).differentiableAt) ?_
  rw [funext (gradient_mul_norm_sq_add (K : ℝ) c)]
  simpa using lipschitzWith_smul (β := E) (K : ℝ)

/-- A gradient step of size `η` on `K / 2 * ‖x‖ ^ 2 + c` multiplies `x` by `1 - η * K`. -/
theorem gradientStep_mul_norm_sq_add (K c η : ℝ) (x : E) :
    gradientStep (fun x : E ↦ K / 2 * ‖x‖ ^ 2 + c) η x = (1 - η * K) • x := by
  rw [gradientStep_def, gradient_mul_norm_sq_add, smul_smul, sub_smul, one_smul]

/-- The iterates of gradient descent with step size `η` on `K / 2 * ‖x‖ ^ 2 + c` are
`(1 - η * K) ^ k • x₀`. -/
theorem gradientDescent_mul_norm_sq_add (K c η : ℝ) (x₀ : E) (k : ℕ) :
    gradientDescent (fun x : E ↦ K / 2 * ‖x‖ ^ 2 + c) η x₀ k = (1 - η * K) ^ k • x₀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [gradientDescent_succ, ih, gradientStep_mul_norm_sq_add, smul_smul, pow_succ']

/-! ### The step `1 / K` -/

/-- At the step `1 / K` the first gradient step reaches the minimizer `0`. -/
example {K : ℝ} (hK : K ≠ 0) (c : ℝ) (x₀ : E) :
    gradientDescent (fun x : E ↦ K / 2 * ‖x‖ ^ 2 + c) K⁻¹ x₀ 1 = 0 := by
  rw [gradientDescent_mul_norm_sq_add, inv_mul_cancel₀ hK]
  simp

/-- At the step `1 / K`, with the lower bound `m = c`, the bound
`∑_{i < k} ‖∇ f (x i)‖ ^ 2 ≤ 2 * (f x₀ - m) / η` on the squared gradient norms holds with equality
for every `k ≥ 1`: only the first gradient is nonzero, and it is `K • x₀`. -/
example {K : ℝ≥0} (hK : 0 < K) (c : ℝ) (x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    let f : E → ℝ := fun x ↦ K / 2 * ‖x‖ ^ 2 + c
    (∑ i ∈ range k, ‖∇ f (gradientDescent f (K : ℝ)⁻¹ x₀ i)‖ ^ 2 ≤
        2 * (f x₀ - c) / (K : ℝ)⁻¹) ∧
      ∑ i ∈ range k, ‖∇ f (gradientDescent f (K : ℝ)⁻¹ x₀ i)‖ ^ 2 =
        2 * (f x₀ - c) / (K : ℝ)⁻¹ := by
  intro f
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  refine ⟨gradientDescent_sum_norm_gradient_sq_le (lipschitzSmoothWith_mul_norm_sq_add K c)
    (fun y ↦ le_add_of_nonneg_left (by positivity)) (by positivity)
    (by rw [inv_mul_cancel₀ hK']) x₀ k, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [f, gradientDescent_mul_norm_sq_add, gradient_mul_norm_sq_add, inv_mul_cancel₀ hK',
    sub_self, sum_range_succ', zero_pow (Nat.succ_ne_zero _), zero_smul, smul_zero, norm_zero]
  simp only [sum_const_zero, pow_zero, one_smul, zero_add, norm_smul, Real.norm_eq_abs,
    NNReal.abs_eq, mul_pow]
  field_simp
  ring

/-- For the half square `x ^ 2 / 2` on `ℝ` with the step `1`, the first iterate is `0` and the
bound on the squared gradient norms is the equality `x₀ ^ 2 = 2 * (x₀ ^ 2 / 2)`. -/
example (x₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    gradientDescent (fun x : ℝ ↦ x ^ 2 / 2) 1 x₀ 1 = 0 ∧
      ∑ i ∈ range k, ‖∇ (fun x : ℝ ↦ x ^ 2 / 2) (gradientDescent (fun x ↦ x ^ 2 / 2) 1 x₀ i)‖ ^ 2 =
        2 * (x₀ ^ 2 / 2) := by
  have hf : (fun x : ℝ ↦ x ^ 2 / 2) = fun x ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 + 0 := by
    funext x
    rw [Real.norm_eq_abs, sq_abs]
    ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [hf]
  simp only [gradientDescent_mul_norm_sq_add, gradient_mul_norm_sq_add, sum_range_succ']
  norm_num
  ring

/-! ### The step `2 / K` -/

/-- At the step `2 / K` the iterates alternate between `x₀` and `-x₀`. -/
example {K : ℝ} (hK : K ≠ 0) (c : ℝ) (x₀ : E) (k : ℕ) :
    gradientDescent (fun x : E ↦ K / 2 * ‖x‖ ^ 2 + c) (2 / K) x₀ k = (-1 : ℝ) ^ k • x₀ := by
  rw [gradientDescent_mul_norm_sq_add, div_mul_cancel₀ _ hK]
  norm_num

/-- At the step `2 / K` the gradients along gradient descent all have norm `|K| * ‖x₀‖`, so they do
not tend to `0` unless `x₀ = 0`. The condition `η * K < 2` of
`TauCeti.tendsto_gradient_gradientDescent` cannot be relaxed to `η * K ≤ 2`. -/
example {K : ℝ} (hK : K ≠ 0) (c : ℝ) {x₀ : E} (hx₀ : x₀ ≠ 0) :
    let f : E → ℝ := fun x ↦ K / 2 * ‖x‖ ^ 2 + c
    ¬ Tendsto (fun k ↦ ∇ f (gradientDescent f (2 / K) x₀ k)) atTop (𝓝 0) := by
  intro f h
  have hnorm (k : ℕ) : ‖∇ f (gradientDescent f (2 / K) x₀ k)‖ = |K| * ‖x₀‖ := by
    simp only [f, gradientDescent_mul_norm_sq_add, gradient_mul_norm_sq_add, div_mul_cancel₀ _ hK]
    norm_num [norm_smul]
  have h' := (continuous_norm.tendsto _).comp h
  simp only [Function.comp_def, hnorm, norm_zero] at h'
  exact mul_ne_zero (abs_ne_zero.2 hK) (norm_ne_zero_iff.2 hx₀) (tendsto_const_nhds_iff.1 h')

/-! ### The cosine -/

/-- The cosine is `1`-smooth. -/
theorem lipschitzSmoothWith_cos : LipschitzSmoothWith ℝ 1 cos := by
  refine .of_lipschitzWith_gradient differentiable_cos ?_
  rw [show ∇ cos = fun x ↦ -sin x from funext fun x ↦ (hasDerivAt_cos x).hasGradientAt'.gradient]
  exact .of_dist_le_mul fun x y ↦ by simpa [dist_neg_neg] using lipschitzWith_sin.dist_le_mul x y

/-- Gradient descent with unit step on the cosine is `x ↦ x + sin x`. -/
example (x : ℝ) : gradientStep cos 1 x = x + sin x := by
  rw [gradientStep_def, (hasDerivAt_cos x).hasGradientAt'.gradient, one_smul, sub_neg_eq_add]

/-- For the cosine, which is `1`-smooth and bounded below by `-1`, the bound on the squared
gradient norms along gradient descent with unit step reads
`∑_{i < k} sin (x i) ^ 2 ≤ 2 * (cos x₀ + 1)`. -/
example (x₀ : ℝ) (k : ℕ) :
    ∑ i ∈ range k, sin (gradientDescent cos 1 x₀ i) ^ 2 ≤ 2 * (cos x₀ + 1) := by
  have h := gradientDescent_sum_norm_gradient_sq_le lipschitzSmoothWith_cos neg_one_le_cos
    one_pos (by norm_num) x₀ k
  simpa [(hasDerivAt_cos _).hasGradientAt'.gradient] using h

end TauCeti.Examples.GradientDescent
