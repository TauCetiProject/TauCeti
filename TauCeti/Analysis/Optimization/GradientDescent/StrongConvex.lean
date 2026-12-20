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
import TauCeti.Analysis.InnerProductSpace.Lipschitz
import TauCeti.Analysis.Optimization.ConvexSmooth

/-!
# Gradient descent for strongly convex smooth functions

For a `μ`-strongly convex, `K`-smooth function on a real Hilbert space,
`TauCeti.gradientDescent_strongConvex_rate` bounds the squared distance to a minimizer
after `k` gradient steps with `0 ≤ μ`, `0 ≤ η` and `η * (μ + K) ≤ 2`.
The factor per step is `1 - 2 * η * μ * K / (μ + K)`. It lies in `[0, 1)` when `η`, `μ` and `K`
are all positive and equals one if any of them vanishes.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.15
  (squared-distance rate for positive modulus and step size).
* A. S. Dalalyan, *Further and stronger analogy between sampling and optimization: Langevin Monte
  Carlo and gradient descent*, COLT 2017, Lemma 1 (the one-step bound
  `StrongConvexOn.norm_sub_smul_sub_le`).
-/

public section

open scoped NNReal Gradient

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {μ η : ℝ} {f : E → ℝ} {xstar : E}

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
  -- The forward map of `toDual ℝ E` in the gradient witness is definitionally `innerSL ℝ`.
  have hstep := hs.norm_sub_smul_sub_le (fun x ↦ (hf.differentiable x).hasGradientAt.hasFDerivAt)
    (lipschitzWith_of_norm_sub_sq_le_mul_inner_sub hco) hη hηK
  have hz := ((isMinOn_univ_iff.mpr hmin).isLocalMin Filter.univ_mem).hasGradientAt_eq_zero
    (hf.differentiable xstar).hasGradientAt
  -- For μ > 0 the difference of the factors is ημ²(2 - η(μ + K)) / (μ + K).
  have hfactor : (1 - η * μ) ^ 2 ≤ 1 - 2 * η * μ * K / (μ + K) := by
    rcases hμ.eq_or_lt with rfl | hμ
    · simp
    field_simp
    linear_combination η * μ ^ 2 * hηK
  refine (le_geom (u := fun n ↦ ‖gradientDescent f η x₀ n - xstar‖ ^ 2)
    ((sq_nonneg _).trans hfactor) k ?_).trans_eq (by rw [gradientDescent_zero])
  intro n _
  rw [gradientDescent_succ, gradientStep_def]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfactor (sq_nonneg _))
  simpa only [hz, smul_zero, sub_zero, mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (hstep (gradientDescent f η x₀ n) xstar) 2

end TauCeti
