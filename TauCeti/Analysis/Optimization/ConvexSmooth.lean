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
# Cocoercivity of convex smooth gradients

For a convex `K`-smooth function on a real Hilbert space,
`ConvexOn.norm_gradient_sub_sq_le_mul_inner` bounds the squared norm of a gradient difference
by `K` times its inner product with the displacement. When `K = 0`, the gradient is constant.

On a set with at least two points, the modulus of strong convexity of a `K`-smooth function is at
most `K` (`StrongConvexOn.le_of_lipschitzSmoothWith`).

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.5
  (gradient cocoercivity for positive `K`).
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

/-- On a set with at least two points, the modulus of strong convexity of a `K`-smooth function is
at most `K`: at two distinct points `x` and `y`, the first-order Taylor remainder is at least
`μ / 2 * ‖y - x‖ ^ 2` and at most `K / 2 * ‖y - x‖ ^ 2`. -/
theorem StrongConvexOn.le_of_lipschitzSmoothWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ≥0} {μ : ℝ} {f : E → ℝ} {s : Set E} (hs : StrongConvexOn s μ f)
    (hf : LipschitzSmoothWith ℝ K f) (hs' : s.Nontrivial) : μ ≤ K := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hs'
  have hlow := hs.add_add_le_of_hasFDerivWithinAt hx hy
    (hf.differentiable x).hasFDerivAt.hasFDerivWithinAt
  have hup := (le_abs_self _).trans (hf.fderiv_norm_le x y)
  rw [dist_eq_norm_sub'] at hup
  refine le_of_mul_le_mul_right ?_ (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)) 2)
  linarith
