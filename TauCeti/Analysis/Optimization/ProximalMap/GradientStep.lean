/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
public import TauCeti.Analysis.Optimization.LipschitzSmooth
public import TauCeti.Analysis.Optimization.ProximalMap.Basic
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Optimization.ConvexSmooth

/-!
# The fundamental inequality of the proximal gradient step

Let `f : E → ℝ` be `μ`-strongly convex and `K`-smooth on a real Hilbert space, `g : E → EReal`
closed proper convex, and `F x = f x + g x`. For a step size `η` with `0 < η` and `η * K ≤ 1`,
the proximal gradient step `p = prox g η (gradientStep f η y)` satisfies the **fundamental
inequality** of proximal gradient descent (Beck 2017, Theorem 10.16, there with `μ = 0`):

`2 * η * (F p - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖p - x‖ ^ 2`

for every `y` and every `x` in the effective domain of `g`, with `F` evaluated through the real
values of `g` there. It is the sum of the quadratic upper bound of `f` at `y`, the strong
convexity of `f` at `y`, and the subgradient inequality of `g` at `p` for the subgradient
`η⁻¹ • (y - η • ∇f y - p)` that characterizes the proximal point. It is the descent inequality
used by the convergence proofs of proximal gradient methods, for instance FISTA.

## Main statements

* `StrongConvexOn.mul_add_toReal_prox_gradientStep_sub_le`: the fundamental inequality of the
  proximal gradient step, for a strongly convex smooth function.

## References

* A. Beck, *First-order methods in optimization*, SIAM, 2017, Theorem 10.16.
-/

public section

open scoped NNReal Gradient RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {μ η : ℝ} {f : E → ℝ} {g : E → EReal}

namespace TauCeti

/-- **The fundamental inequality of the proximal gradient step** (Beck 2017, Theorem 10.16, in its
strongly convex form). Let `f` be globally `K`-smooth and `μ`-strongly convex on a set `s`
containing `y` and `x`, let `g` be closed proper convex with `g x ≠ ⊤`, and let `0 < η` with
`η * K ≤ 1`. Then the proximal gradient step `p = prox g η (gradientStep f η y)` satisfies
`2 * η * (F p - F x) ≤ (1 - η * μ) * ‖y - x‖ ^ 2 - ‖p - x‖ ^ 2`, where
`F = f + g` is evaluated through the real values of `g`, which are finite at `p` and `x`. The
modulus `μ` may be any real number; for `μ = 0` the function `f` need only be convex. -/
theorem _root_.StrongConvexOn.mul_add_toReal_prox_gradientStep_sub_le {s : Set E}
    (hs : StrongConvexOn s μ f) (hf : LipschitzSmoothWith ℝ K f) (hg : ClosedProperConvex g)
    (hη : 0 < η) (hηK : η * K ≤ 1) {y x : E} (hy : y ∈ s) (hx : x ∈ s) (hgx : g x ≠ ⊤) :
    2 * η * (f (prox g η (gradientStep f η y)) +
        (g (prox g η (gradientStep f η y))).toReal - (f x + (g x).toReal)) ≤
      (1 - η * μ) * ‖y - x‖ ^ 2 - ‖prox g η (gradientStep f η y) - x‖ ^ 2 := by
  set z := gradientStep f η y with hz
  set p := prox g η z
  set w := ∇ f y
  have hgp := toReal_add_le_toReal_of_mem_subdifferential (innerₗ E)
    (inv_smul_sub_prox_mem_subdifferential hg hη z) hgx
  rw [innerₗ_apply_apply, real_inner_smul_right] at hgp
  have htan := hs.add_add_le_of_hasFDerivWithinAt hy hx
    (hf.differentiable y).hasFDerivAt.hasFDerivWithinAt
  rw [← inner_gradient_left, norm_sub_rev x y] at htan
  have hup := hf.le_add_inner_gradient_add y p
  have hinv : η * (η⁻¹ * ⟪x - p, z - p⟫) = ⟪x - p, y - p⟫ - η * ⟪x - p, w⟫ := by
    rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul, hz, gradientStep_def, sub_right_comm,
      inner_sub_right, real_inner_smul_right]
  have hw : ⟪w, p - y⟫ - ⟪w, x - y⟫ + ⟪x - p, w⟫ = 0 := by
    rw [real_inner_comm w (x - p), ← inner_sub_right, ← inner_add_right,
      show p - y - (x - y) + (x - p) = 0 by abel, inner_zero_right]
  have hpol : 2 * ⟪x - p, y - p⟫ = ‖x - p‖ ^ 2 + ‖y - p‖ ^ 2 - ‖x - y‖ ^ 2 := by
    have h := norm_sub_sq_real (x - p) (y - p)
    rw [sub_sub_sub_cancel_right] at h
    linarith
  rw [norm_sub_rev x p, norm_sub_rev y p, norm_sub_rev x y] at hpol
  have hslack : 0 ≤ (1 - η * K) * ‖p - y‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linear_combination 2 * η * hup + 2 * η * htan + 2 * η * hgp - 2 * hinv + 2 * η * hw - hpol +
    hslack

end TauCeti

end
