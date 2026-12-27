/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Optimization.ConvexSmooth
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Examples of smooth functions and their gradient inequalities

The sine and the logistic loss have the smoothness constants `1` and `1 / 4`; the logistic loss
is moreover convex, so the sigmoid is cocoercive with constant `4`. For
`K / 2 * ‖x‖ ^ 2 + c` with `0 ≤ K`, which is convex and `K`-smooth, the gradient inequalities for
convex smooth functions are equalities. For `-‖x‖ ^ 2 / 2 + c`, which is `1`-smooth and, on a
nontrivial space, not convex, cocoercivity fails at every pair of distinct points. The strongly
convex inequality for a quadratic form with moduli `μ` and `K` is an equality along eigenvectors
with eigenvalue `μ` or `K`.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.5
  (convex smooth functions) and Theorem 2.1.12 (the strongly convex inequality).
-/

open TauCeti Real
open scoped Gradient InnerProductSpace NNReal

/-- The sine is `1`-smooth. -/
example : LipschitzSmoothWith ℝ 1 sin :=
  .of_lipschitzWith_gradient differentiable_sin <| by
    rw [show ∇ sin = cos from funext fun x ↦ (hasDerivAt_sin x).hasGradientAt'.gradient]
    exact lipschitzWith_cos

/-- The sine is not `0`-smooth: its derivative is not constant. -/
example : ¬ LipschitzSmoothWith ℝ 0 sin := fun h ↦ by
  have := h.lipschitzWith_gradient.dist_le_mul 0 π
  norm_num [gradient_eq_deriv', Real.deriv_sin, dist_eq_norm] at this

/-- The logistic loss `log (1 + exp x)` is convex and `1 / 4`-smooth, so by
`ConvexOn.norm_gradient_sub_sq_le_mul_inner` its derivative, the sigmoid, is cocoercive with
constant `4`: `4 * (sigmoid x - sigmoid y) ^ 2 ≤ (sigmoid x - sigmoid y) * (x - y)`. -/
example : ConvexOn ℝ Set.univ (fun x ↦ log (1 + exp x)) ∧
    LipschitzSmoothWith ℝ 4⁻¹ (fun x ↦ log (1 + exp x)) ∧
    ∀ x y, 4 * (sigmoid x - sigmoid y) ^ 2 ≤ (sigmoid x - sigmoid y) * (x - y) := by
  have hd := hasDerivAt_log_one_add_exp
  have hg : ∇ (fun x ↦ log (1 + exp x)) = sigmoid :=
    funext fun x ↦ (hd x).hasGradientAt'.gradient
  have hc : ConvexOn ℝ Set.univ (fun x ↦ log (1 + exp x)) :=
    Monotone.convexOn_univ_of_deriv (fun x ↦ (hd x).differentiableAt)
      (deriv_log_one_add_exp ▸ sigmoid_strictMono.monotone)
  have hs : LipschitzSmoothWith ℝ 4⁻¹ (fun x ↦ log (1 + exp x)) :=
    .of_lipschitzWith_gradient (fun x ↦ (hd x).differentiableAt) (hg ▸ lipschitzWith_sigmoid)
  refine ⟨hc, hs, fun x y ↦ ?_⟩
  have h := hc.norm_gradient_sub_sq_le_mul_inner hs x y
  rw [hg, Real.norm_eq_abs, sq_abs, RCLike.inner_apply', conj_trivial] at h
  push_cast at h
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For `K / 2 * ‖x‖ ^ 2 + c` the two sides of the lower bound for convex smooth functions agree.
For `0 ≤ K` this is equality in `ConvexOn.add_inner_gradient_add_le`; the identity holds for every
real `K`. -/
example {K c : ℝ} (x y : E) :
    let f : E → ℝ := fun z ↦ K / 2 * ‖z‖ ^ 2 + c
    f x + ⟪∇ f x, y - x⟫_ℝ + ‖∇ f y - ∇ f x‖ ^ 2 / (2 * K) = f y := by
  simp only [gradient_mul_norm_sq_add, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm x y]
  field_simp
  ring

/-- For `K / 2 * ‖x‖ ^ 2 + c` the two sides of the cocoercivity inequality agree. For `0 ≤ K`
this is equality in `ConvexOn.norm_gradient_sub_sq_le_mul_inner`. For negative `K` it is only a
signed identity, since on a nontrivial space the gradient is not cocoercive: for `K = -1` it
reads `‖∇ f x - ∇ f y‖ ^ 2 = -⟪∇ f x - ∇ f y, x - y⟫`. -/
example {K c : ℝ} (x y : E) :
    let f : E → ℝ := fun z ↦ K / 2 * ‖z‖ ^ 2 + c
    ‖∇ f x - ∇ f y‖ ^ 2 = K * ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  simp only [gradient_mul_norm_sq_add, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- The function `-‖x‖ ^ 2 / 2 + c` is `1`-smooth, but cocoercivity with constant `1` fails at
every pair of distinct points. -/
example {c : ℝ} :
    let f : E → ℝ := fun z ↦ -1 / 2 * ‖z‖ ^ 2 + c
    LipschitzSmoothWith ℝ 1 f ∧
      ∀ x y, x ≠ y → ¬ ‖∇ f x - ∇ f y‖ ^ 2 ≤ 1 * ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  refine ⟨by simpa using lipschitzSmoothWith_mul_norm_sq_add (E := E) (-1) c, fun x y hxy ↦ ?_⟩
  · have hd : 0 < ‖x - y‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) 2
    simp only [gradient_mul_norm_sq_add, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith

/-- For the quadratic `⟪A x, x⟫ / 2` of a symmetric `A`, the strongly convex inequality with moduli
`μ` and `K` is an equality at two points whose difference is an eigenvector for `μ` or `K`. In
particular it is sharp for `(x₁ ^ 2 + 4 * x₂ ^ 2) / 2` along both coordinate axes. -/
example {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {μ K c : ℝ} (hc : c = μ ∨ c = K)
    {x y : E} (hxy : A (x - y) = c • (x - y)) :
    let f : E → ℝ := fun z ↦ ⟪A z, z⟫_ℝ / 2
    μ * K * ‖x - y‖ ^ 2 + ‖∇ f x - ∇ f y‖ ^ 2 = (μ + K) * ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  intro f
  rw [(hA.hasGradientAt_inner_apply_self_div_two x).gradient,
    (hA.hasGradientAt_inner_apply_self_div_two y).gradient, ← map_sub, hxy]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  rcases hc with rfl | rfl <;> ring
