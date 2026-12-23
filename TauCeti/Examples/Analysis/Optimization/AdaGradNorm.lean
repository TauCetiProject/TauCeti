/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Optimization.AdaGradNorm
import TauCeti.Analysis.Optimization.GradientDescent.Basic

/-!
# Examples of AdaGrad-Norm

AdaGrad-Norm updates `b (k + 1) = √(b k ^ 2 + ‖∇ f (x k)‖ ^ 2)` and
`x (k + 1) = x k - (η / b (k + 1)) • ∇ f (x k)`. These examples test its step sizes against
three extreme cases.

* **A large initial accumulator.** If `η * K ≤ b 0`, every step is a gradient step whose size
  `s = η / b (k + 1)` satisfies `s * K ≤ 1`, the step-size condition of gradient descent on a
  `K`-smooth function; when `0 < K` this says `s ≤ 1 / K`. On the half square
  `K / 2 * ‖x‖ ^ 2 + c` with `0 ≤ η`, each step then multiplies the iterate by
  `1 - η / b (k + 1) * K ∈ [0, 1]`, so the norms of the iterates never increase. Whatever `b 0`,
  the iterates tend to the minimizer `0` when `0 < K` and `0 < η`.
* **A tiny initial accumulator.** Whatever `b 0`, if `0 ≤ η` and `∇ f (x 0) ≠ 0`, the first step
  size `η / b 1` is at most `η / ‖∇ f (x 0)‖`; and if `0 ≤ η`, the first step has length at most
  `η`. With `b 0 = 0` and `∇ f (x 0) ≠ 0` it is a normalized gradient step of length exactly `η`,
  so the bound `TauCeti.adaGradNorm_norm_sub_le` on the step length is attained.
* **A constant function.** The gradients vanish, so the iterates never move, and the accumulator
  never moves when `0 ≤ b 0`.

## References

* R. Ward, X. Wu and L. Bottou, *AdaGrad stepsizes: sharp convergence over nonconvex
  landscapes*, ICML 2019, arXiv:1806.01811.
-/

open Filter Topology TauCeti
open scoped NNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {η : ℝ} {x : ℕ → E} {b : ℕ → ℝ}

/-! ### A large initial accumulator -/

/-- If `η * K ≤ b 0`, AdaGrad-Norm is gradient descent with step sizes `s = η / b (k + 1)`
satisfying `s * K ≤ 1`, that is, `s ≤ 1 / K` when `0 < K`. -/
example {K : ℝ≥0} {f : E → ℝ} (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ f (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ f (x k)) (h0 : η * K ≤ b 0) (k : ℕ) :
    x (k + 1) = gradientStep f (η / b (k + 1)) (x k) ∧ η / b (k + 1) * K ≤ 1 :=
  ⟨by rw [gradientStep_def, hx],
    adaGradNorm_div_mul_le_one (g := fun i ↦ ∇ f (x i)) (hb k)
      (h0.trans (adaGradNorm_monotone hb k.zero_le))⟩

/-- On the half square, a step of AdaGrad-Norm multiplies the iterate by `1 - η / b (k + 1) * K`.
If `0 ≤ η` and `η * K ≤ b 0`, these factors lie in `[0, 1]`, so the norms of the iterates never
increase. -/
example {K : ℝ≥0} {c : ℝ} (hη : 0 ≤ η)
    (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ (fun z : E ↦ K / 2 * ‖z‖ ^ 2 + c) (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ (fun z : E ↦ K / 2 * ‖z‖ ^ 2 + c) (x k))
    (h0 : η * K ≤ b 0) : Antitone fun k ↦ ‖x k‖ := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hle := adaGradNorm_div_mul_le_one (g := fun i ↦ ∇ (fun z : E ↦ K / 2 * ‖z‖ ^ 2 + c) (x i))
    (hb k) (h0.trans (adaGradNorm_monotone hb k.zero_le))
  have hb0 : 0 ≤ b (k + 1) := (hb k).symm ▸ Real.sqrt_nonneg _
  have hs : 0 ≤ η / b (k + 1) * K := mul_nonneg (div_nonneg hη hb0) K.coe_nonneg
  have hstep : x (k + 1) = (1 - η / b (k + 1) * K) • x k := by
    rw [hx, gradient_mul_norm_sq_add, smul_smul, sub_smul, one_smul]
  rw [hstep, norm_smul, Real.norm_of_nonneg (by linarith)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- On the half square with `0 < K` and `0 < η`, the iterates of AdaGrad-Norm tend to the
minimizer `0`, for every initial accumulator `b 0`. -/
example {K : ℝ≥0} {c : ℝ} (hK : 0 < K) (hη : 0 < η)
    (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ (fun z : E ↦ K / 2 * ‖z‖ ^ 2 + c) (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ (fun z : E ↦ K / 2 * ‖z‖ ^ 2 + c) (x k)) :
    Tendsto x atTop (𝓝 0) := by
  have hgrad : ∇ (fun z : E ↦ K / 2 * ‖z‖ ^ 2 + c) = fun z ↦ (K : ℝ) • z :=
    funext (gradient_mul_norm_sq_add (K : ℝ) c)
  have hf : LipschitzSmoothWith ℝ K fun z : E ↦ K / 2 * ‖z‖ ^ 2 + c := by
    refine .of_lipschitzWith_gradient
      (fun z ↦ (hasGradientAt_mul_norm_sq_add (K : ℝ) c z).differentiableAt) ?_
    rw [hgrad]
    simpa using lipschitzWith_smul (K : ℝ) (β := E)
  have hm (y : E) : c ≤ K / 2 * ‖y‖ ^ 2 + c := le_add_of_nonneg_left (by positivity)
  refine (tendsto_const_smul_iff₀ (NNReal.coe_ne_zero.2 hK.ne')).mp ?_
  simpa only [hgrad, smul_zero] using tendsto_gradient_adaGradNorm hf hm hη hb hx

/-! ### A tiny initial accumulator -/

/-- Whatever the initial accumulator, if `0 ≤ η` and `∇ f (x 0) ≠ 0`, the first step size
`η / b 1` is at most `η / ‖∇ f (x 0)‖`. -/
example {f : E → ℝ} (hη : 0 ≤ η) (hb : b 1 = √(b 0 ^ 2 + ‖∇ f (x 0)‖ ^ 2))
    (hg : ∇ f (x 0) ≠ 0) : η / b 1 ≤ η / ‖∇ f (x 0)‖ :=
  div_le_div_of_nonneg_left hη (norm_pos_iff.2 hg)
    (adaGradNorm_norm_le_succ (g := fun k ↦ ∇ f (x k)) hb)

/-- With `b 0 = 0`, the first step of AdaGrad-Norm is the normalized gradient step
`x 0 - (η / ‖∇ f (x 0)‖) • ∇ f (x 0)`, of length exactly `η` when `0 ≤ η` and `∇ f (x 0) ≠ 0`:
the bound `TauCeti.adaGradNorm_norm_sub_le` on the step length is attained. -/
example {f : E → ℝ} (hη : 0 ≤ η) (hb0 : b 0 = 0) (hb : b 1 = √(b 0 ^ 2 + ‖∇ f (x 0)‖ ^ 2))
    (hx : x 1 = x 0 - (η / b 1) • ∇ f (x 0)) (hg : ∇ f (x 0) ≠ 0) :
    b 1 = ‖∇ f (x 0)‖ ∧ ‖x 1 - x 0‖ = η := by
  have hb1 : b 1 = ‖∇ f (x 0)‖ := by
    rw [hb, hb0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨hb1, ?_⟩
  rw [hx, sub_sub_cancel_left, norm_neg, hb1, div_eq_mul_inv]
  exact norm_smul_inv_norm' (𝕜 := ℝ) hη hg

/-! ### A constant function -/

/-- On a constant function with `0 ≤ b 0`, the accumulator and the iterates of AdaGrad-Norm never
move. -/
example {c : ℝ} (hb0 : 0 ≤ b 0) (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ (fun _ : E ↦ c) (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ (fun _ : E ↦ c) (x k)) (k : ℕ) :
    b k = b 0 ∧ x k = x 0 := by
  have hgrad : ∇ (fun _ : E ↦ c) = 0 := gradient_const' c
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [hb k, hx k, hgrad]
    simp [ih.1, ih.2, Real.sqrt_sq hb0]
