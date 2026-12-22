/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.Basic
public import TauCeti.Analysis.Optimization.GradientDescent.Basic
import TauCeti.Analysis.Calculus.Gradient.LocalExtr
import TauCeti.Analysis.Convex.Cocoercive
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.InnerProductSpace.Lipschitz
import TauCeti.Analysis.Optimization.ConvexSmooth

/-!
# Gradient descent for strongly convex smooth functions

Let `f` be a differentiable, `μ`-strongly convex function on a real Hilbert space with
`K`-Lipschitz gradient. For `0 ≤ η` and `η * (μ + K) ≤ 2`, the gradient step is Lipschitz with
constant `max (1 - η * μ) 0` (`StrongConvexOn.lipschitzWith_gradientStep`), and
`StrongConvexOn.norm_gradientDescent_sub_le` bounds the distance to any stationary point after
`k` steps by `(max (1 - η * μ) 0) ^ k` times the initial distance. For `0 < μ ≤ K` and
`η = 2 / (μ + K)`, the factor per step is `(K - μ) / (K + μ)`.

For `0 ≤ μ` and `K`-smooth `f`, `TauCeti.gradientDescent_strongConvex_rate` bounds the
squared distance to a minimizer under the same step restriction. Its factor per step is
`1 - 2 * η * μ * K / (μ + K)`. It lies in `[0, 1)` when `η`, `μ` and `K` are all positive
and equals one if any of them vanishes.

For `0 ≤ μ`, `0 ≤ η` and `η * K ≤ 1`, a single gradient step also multiplies the squared distance
between two points by at most `1 - η * μ`
(`StrongConvexOn.norm_gradientStep_sub_gradientStep_sq_le`), in particular the squared distance to
a minimizer (`StrongConvexOn.norm_gradientStep_sub_sq_le`).
This restriction on the step does not involve `μ`, and the bound is linear in the squared distance,
so it passes to expectations; it drives the rates of stochastic gradient descent. On a nontrivial
space such a step also satisfies `η * μ ≤ 1` (`StrongConvexOn.mul_le_one_of_lipschitzSmoothWith`).

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.15
  (squared-distance rate for positive modulus and step size).
* A. S. Dalalyan, *Further and stronger analogy between sampling and optimization: Langevin Monte
  Carlo and gradient descent*, COLT 2017, Lemma 1 (the one-step bound
  `StrongConvexOn.lipschitzWith_sub_smul`).
-/

public section

open scoped NNReal Gradient InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {μ η : ℝ} {f : E → ℝ} {xstar : E}

/-- **The gradient step is Lipschitz.** For a differentiable, `μ`-strongly convex function with
`K`-Lipschitz gradient, `0 ≤ η` and `η * (μ + K) ≤ 2`, the gradient step with step size `η` is
`(1 - η * μ)`-Lipschitz, where `(1 - η * μ).toNNReal` is `max (1 - η * μ) 0`. The modulus `μ` may
be any real number. -/
theorem _root_.StrongConvexOn.lipschitzWith_gradientStep
    (hs : StrongConvexOn Set.univ μ f) (hf : Differentiable ℝ f) (hL : LipschitzWith K (∇ f))
    (hη : 0 ≤ η) (hηK : η * (μ + K) ≤ 2) :
    LipschitzWith (1 - η * μ).toNNReal (gradientStep f η) := by
  rw [funext (gradientStep_def f η)]
  -- The forward map of `toDual ℝ E` in the gradient witness is definitionally `innerSL ℝ`.
  exact hs.lipschitzWith_sub_smul (fun x ↦ (hf x).hasGradientAt.hasFDerivAt) hL hη hηK

/-- For a differentiable, `μ`-strongly convex function with `K`-Lipschitz gradient, gradient descent
with `0 ≤ η` and `η * (μ + K) ≤ 2` multiplies the distance to any stationary point `xstar`
by at most `(max (1 - η * μ) 0) ^ k` in `k` steps. The modulus `μ` may be any real number. -/
theorem _root_.StrongConvexOn.norm_gradientDescent_sub_le
    (hs : StrongConvexOn Set.univ μ f) (hf : Differentiable ℝ f) (hL : LipschitzWith K (∇ f))
    (hz : ∇ f xstar = 0) (hη : 0 ≤ η) (hηK : η * (μ + K) ≤ 2) (x₀ : E) (k : ℕ) :
    ‖gradientDescent f η x₀ k - xstar‖ ≤
      ((1 - η * μ).toNNReal : ℝ) ^ k * ‖x₀ - xstar‖ := by
  have hstep := hs.lipschitzWith_gradientStep hf hL hη hηK
  have hfix : gradientStep f η xstar = xstar := by
    rw [gradientStep_def, hz, smul_zero, sub_zero]
  simpa only [gradientDescent_def, Function.iterate_fixed hfix, NNReal.coe_pow] using
    lipschitzWith_iff_norm_sub_le.mp (hstep.iterate k) x₀ xstar

/-- For a `μ`-strongly convex, `K`-smooth function with `0 ≤ μ` and minimizer `xstar`,
gradient descent with `0 ≤ η` and `η * (μ + K) ≤ 2` bounds the squared distance to `xstar`
by `(1 - 2 * η * μ * K / (μ + K)) ^ k` times the initial squared distance after `k` steps. -/
theorem gradientDescent_strongConvex_rate
    (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f)
    (hmin : ∀ y, f xstar ≤ f y) (hη : 0 ≤ η) (hηK : η * (μ + K) ≤ 2) (x₀ : E) (k : ℕ) :
    ‖gradientDescent f η x₀ k - xstar‖ ^ 2 ≤
      (1 - 2 * η * μ * K / (μ + K)) ^ k * ‖x₀ - xstar‖ ^ 2 := by
  have hc := strongConvexOn_zero.mp (hs.mono hμ)
  have hco := hc.norm_gradient_sub_sq_le_mul_inner hf
  have hz := ((isMinOn_univ_iff.mpr hmin).isLocalMin Filter.univ_mem).hasGradientAt_eq_zero
    hf.differentiable.differentiableAt.hasGradientAt
  have hnorm := hs.norm_gradientDescent_sub_le hf.differentiable
    (lipschitzWith_of_norm_sub_sq_le_mul_inner_sub hco) hz hη hηK x₀ k
  -- For μ > 0 the difference of the factors is ημ²(2 - η(μ + K)) / (μ + K).
  have hfactor : (1 - η * μ) ^ 2 ≤ 1 - 2 * η * μ * K / (μ + K) := by
    rcases hμ.eq_or_lt with rfl | hμ
    · simp
    field_simp
    linear_combination η * μ ^ 2 * hηK
  refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
  rw [mul_pow, pow_right_comm]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) ?_ k) (sq_nonneg _)
  refine le_trans ?_ hfactor
  rw [sq_le_sq, NNReal.abs_eq]
  exact Real.coe_toNNReal_le _

/-- For a `μ`-strongly convex, `K`-smooth function with `0 ≤ μ`, a gradient step with `0 ≤ η` and
`η * K ≤ 1` multiplies the squared distance between any two points by at most `1 - η * μ`:
`‖gradientStep f η x - gradientStep f η y‖ ^ 2 ≤ (1 - η * μ) * ‖x - y‖ ^ 2`. -/
theorem _root_.StrongConvexOn.norm_gradientStep_sub_gradientStep_sq_le
    (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f)
    (hη : 0 ≤ η) (hηK : η * K ≤ 1) (x y : E) :
    ‖gradientStep f η x - gradientStep f η y‖ ^ 2 ≤ (1 - η * μ) * ‖x - y‖ ^ 2 := by
  -- Strong monotonicity and cocoercivity of the gradient.
  have hmono := hs.le_inner_gradient_sub_of_differentiableAt (Set.mem_univ x)
    (Set.mem_univ y) (hf.differentiable x) (hf.differentiable y)
  have hco := (strongConvexOn_zero.mp (hs.mono hμ)).norm_gradient_sub_sq_le_mul_inner hf x y
  have hI : 0 ≤ ⟪∇ f x - ∇ f y, x - y⟫_ℝ := (mul_nonneg hμ (sq_nonneg _)).trans hmono
  have heq : gradientStep f η x - gradientStep f η y = x + (-η) • (∇ f x - ∇ f y) - y := by
    rw [gradientStep_def, gradientStep_def, neg_smul, smul_sub]
    abel
  rw [heq, norm_add_smul_sub_sq]
  nlinarith [mul_le_mul_of_nonneg_left hco (sq_nonneg η), mul_le_mul_of_nonneg_left hmono hη,
    mul_nonneg (mul_nonneg hη hI) (sub_nonneg.2 hηK)]

/-- For a `μ`-strongly convex, `K`-smooth function with `0 ≤ μ` and minimizer `xstar`, a gradient
step with `0 ≤ η` and `η * K ≤ 1` multiplies the squared distance to `xstar` by at most
`1 - η * μ`: `‖gradientStep f η x - xstar‖ ^ 2 ≤ (1 - η * μ) * ‖x - xstar‖ ^ 2`. -/
theorem _root_.StrongConvexOn.norm_gradientStep_sub_sq_le
    (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f)
    (hmin : ∀ y, f xstar ≤ f y) (hη : 0 ≤ η) (hηK : η * K ≤ 1) (x : E) :
    ‖gradientStep f η x - xstar‖ ^ 2 ≤ (1 - η * μ) * ‖x - xstar‖ ^ 2 := by
  have hz := ((isMinOn_univ_iff.mpr hmin).isLocalMin Filter.univ_mem).hasGradientAt_eq_zero
    hf.differentiable.differentiableAt.hasGradientAt
  have hfix : gradientStep f η xstar = xstar := by
    rw [gradientStep_def, hz, smul_zero, sub_zero]
  simpa only [hfix] using hs.norm_gradientStep_sub_gradientStep_sq_le hμ hf hη hηK x xstar

/-- On a nontrivial space, a step size `0 ≤ η` with `η * K ≤ 1` for a `μ`-strongly convex,
`K`-smooth function with `0 ≤ μ` also satisfies `η * μ ≤ 1`, so the contraction factor
`1 - η * μ` of a gradient step is nonnegative. -/
theorem _root_.StrongConvexOn.mul_le_one_of_lipschitzSmoothWith [Nontrivial E]
    (hμ : 0 ≤ μ) (hs : StrongConvexOn Set.univ μ f) (hf : LipschitzSmoothWith ℝ K f)
    (hη : 0 ≤ η) (hηK : η * K ≤ 1) : η * μ ≤ 1 := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  have hpos : 0 < ‖x - y‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    positivity
  have := (sq_nonneg _).trans (hs.norm_gradientStep_sub_gradientStep_sq_le hμ hf hη hηK x y)
  nlinarith

end TauCeti
