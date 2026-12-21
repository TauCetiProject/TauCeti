/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Optimization.LipschitzSmooth
import TauCeti.Analysis.Convex.Cocoercive
import TauCeti.Analysis.Convex.Strong

/-!
# Gradient inequalities for convex and strongly convex smooth functions

Let `f` be a `K`-smooth function on a real Hilbert space.

If `f` is convex, it lies above each tangent hyperplane by at least `‖∇ f y - ∇ f x‖ ^ 2 / (2 * K)`
(`ConvexOn.add_inner_gradient_add_le`), and its gradient is cocoercive: the squared norm of a
gradient difference is at most `K` times its inner product with the displacement
(`ConvexOn.norm_gradient_sub_sq_le_mul_inner`). When `K = 0`, the gradient is constant.

If `f` is `μ`-strongly convex, the shifted gradient `∇ f - μ • id` is cocoercive, and this gives

`μ * K * ‖x - y‖ ^ 2 + ‖∇ f x - ∇ f y‖ ^ 2 ≤ (μ + K) * ⟪∇ f x - ∇ f y, x - y⟫`

(`StrongConvexOn.mul_norm_sub_sq_add_norm_gradient_sub_sq_le`). Nesterov deduces the
linear rate of gradient descent on strongly convex functions from it. The modulus `μ` is any real
number; it is at most `K` as soon as the domain has two points
(`StrongConvexOn.le_of_lipschitzSmoothWith`).

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.5
  (the lower bound and cocoercivity, for positive `K`) and Theorem 2.1.12 (the strongly convex
  inequality, for positive `μ`).
-/

public section

open TauCeti
open scoped NNReal Gradient InnerProductSpace

/-- The gradient of a convex `K`-smooth function satisfies the cocoercivity inequality
`‖∇ f x - ∇ f y‖² ≤ K * ⟪∇ f x - ∇ f y, x - y⟫`, including when `K = 0`. -/
theorem ConvexOn.norm_gradient_sub_sq_le_mul_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℝ≥0} {f : E → ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hf : LipschitzSmoothWith ℝ K f) (x y : E) :
    ‖∇ f x - ∇ f y‖ ^ 2 ≤ K * ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  refine norm_sub_sq_le_mul_inner_sub (G := ∇ f) (fun u v ↦ ?_) hf.le_add_inner_gradient_add x y
  rw [inner_gradient_left]
  exact hc.add_le_of_hasFDerivWithinAt (Set.mem_univ u) (Set.mem_univ v)
    (hf.differentiable u).hasFDerivAt.hasFDerivWithinAt

/-- **The lower bound for convex smooth functions.** A convex `K`-smooth function lies above its
tangent hyperplane at `x` by at least `‖∇ f y - ∇ f x‖ ^ 2 / (2 * K)` at `y`. For `K = 0` the
last term is `0` by the convention for division by `0`. -/
theorem ConvexOn.add_inner_gradient_add_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℝ≥0} {f : E → ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hf : LipschitzSmoothWith ℝ K f) (x y : E) :
    f x + ⟪∇ f x, y - x⟫_ℝ + ‖∇ f y - ∇ f x‖ ^ 2 / (2 * K) ≤ f y := by
  -- Compare the tangent hyperplane at `x` with the tangent paraboloid at `y`, at the minimizer
  -- `y - K⁻¹ • (∇ f y - ∇ f x)` of their difference.
  set v := ∇ f y - ∇ f x
  have hlow := hc.add_le_of_hasFDerivWithinAt (Set.mem_univ x)
    (Set.mem_univ (y - (K : ℝ)⁻¹ • v)) (hf.differentiable x).hasFDerivAt.hasFDerivWithinAt
  have hup := hf.le_add_inner_gradient_add y (y - (K : ℝ)⁻¹ • v)
  have hv : ⟪∇ f y, v⟫_ℝ - ⟪∇ f x, v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  rw [← inner_gradient_left, sub_right_comm] at hlow
  rw [sub_sub_cancel_left] at hup
  simp only [inner_sub_right, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs] at hlow hup ⊢
  rcases eq_or_ne (K : ℝ) 0 with hK | hK
  · simp only [hK, inv_zero, zero_mul, zero_div, div_zero, mul_zero, sub_zero, neg_zero,
      add_zero] at *
    exact hlow.trans hup
  · field_simp at hlow hup ⊢
    linarith

/-- **The strongly convex gradient inequality.** For a `μ`-strongly convex, `K`-smooth function
and every real `μ`, cocoercivity of the shifted gradient `∇ f - μ • id` gives
`μ * K * ‖x - y‖ ^ 2 + ‖∇ f x - ∇ f y‖ ^ 2 ≤ (μ + K) * ⟪∇ f x - ∇ f y, x - y⟫`. For `μ = 0` this
is the cocoercivity inequality `ConvexOn.norm_gradient_sub_sq_le_mul_inner`; for `0 < μ` it
combines strong monotonicity and cocoercivity of the gradient. -/
theorem StrongConvexOn.mul_norm_sub_sq_add_norm_gradient_sub_sq_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℝ≥0} {μ : ℝ} {f : E → ℝ}
    (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f) (x y : E) :
    μ * K * ‖x - y‖ ^ 2 + ‖∇ f x - ∇ f y‖ ^ 2 ≤ (μ + K) * ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  -- The Riesz map `toDual` in the gradient witness agrees with `innerSL`.
  have hdual (v : E) : InnerProductSpace.toDual ℝ E v = innerSL ℝ v := by
    ext; simp only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have h := hs.norm_sub_sq_le_mul_inner_sub
    (fun x ↦ by rw [← hdual]; exact (hf.differentiable x).hasGradientAt.hasFDerivAt)
    hf.lipschitzWith_gradient x y
  rw [sub_sub_sub_comm, ← smul_sub] at h
  generalize ∇ f x - ∇ f y = v at h ⊢
  rw [norm_sub_sq_real, inner_sub_left] at h
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, real_inner_self_eq_norm_sq] at h
  linear_combination h

/-- For a `μ`-strongly convex, `K`-smooth function with `0 < μ + K`, the gradient satisfies
`μ * K / (μ + K) * ‖x - y‖ ^ 2 + 1 / (μ + K) * ‖∇ f x - ∇ f y‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫`. -/
theorem StrongConvexOn.inner_gradient_sub_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ℝ≥0} {μ : ℝ} {f : E → ℝ} (hμK : 0 < μ + K)
    (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f) (x y : E) :
    μ * K / (μ + K) * ‖x - y‖ ^ 2 + 1 / (μ + K) * ‖∇ f x - ∇ f y‖ ^ 2 ≤
      ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, ← add_div, div_le_iff₀' hμK]
  exact hs.mul_norm_sub_sq_add_norm_gradient_sub_sq_le hf x y

/-- The strong convexity modulus of a `K`-smooth function, on any set with at least two points of
a real normed space, is at most `K`. -/
theorem StrongConvexOn.le_of_lipschitzSmoothWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ≥0} {μ : ℝ} {f : E → ℝ} {s : Set E} (hs : StrongConvexOn s μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hs' : s.Nontrivial) : μ ≤ K := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hs'
  have hlow := hs.add_add_le_of_hasFDerivWithinAt hx hy
    (hf.differentiable x).hasFDerivAt.hasFDerivWithinAt
  have hup := (Real.le_norm_self _).trans (hf.fderiv_norm_le x y)
  rw [dist_eq_norm_sub'] at hup
  have hd : 0 < ‖y - x‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)) 2
  exact le_of_mul_le_mul_right (by linear_combination 2 * hlow + 2 * hup) hd
