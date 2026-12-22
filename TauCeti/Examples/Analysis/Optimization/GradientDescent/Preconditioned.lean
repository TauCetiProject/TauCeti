/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Optimization.GradientDescent.Basic
import TauCeti.Analysis.Optimization.GradientDescent.Preconditioned

/-!
# Examples of preconditioned gradient descent

With the identity preconditioner and `p = 1`, the scaled gradient is the gradient: the
preconditioned step is the gradient step, its sufficient decrease is that of a gradient step with
`η * K ≤ 1`, and the bound on the sum is the bound for gradient descent.
-/

open TauCeti Finset
open scoped NNReal InnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {f : E → ℝ} {η m : ℝ}

/-- With the identity preconditioner, preconditioned sufficient decrease is the sufficient
decrease of a gradient step with `η * K ≤ 1`. -/
example (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η) (hηK : η * K ≤ 1) (x : E) :
    f (gradientStep f η x) ≤ f x - η / 2 * ‖∇ f x‖ ^ 2 := by
  simpa [gradientStep_def, real_inner_self_eq_norm_sq] using
    hf.apply_sub_smul_symm_gradient_le (P := .refl ℝ E) (p := 1) (fun v ↦ by simp) hη hηK x

/-- With the identity preconditioner, `TauCeti.preconditioned_sum_le` is the bound on the squared
gradient norms along gradient descent. -/
example (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hη : 0 < η) (hηK : η * K ≤ 1)
    (x₀ : E) (k : ℕ) :
    ∑ i ∈ range k, ‖∇ f (gradientDescent f η x₀ i)‖ ^ 2 ≤ 2 * (f x₀ - m) / η := by
  simpa [real_inner_self_eq_norm_sq] using
    preconditioned_sum_le hf hm (.refl ℝ E) (p := 1) (fun v ↦ by simp) hη hηK
      (gradientDescent f η x₀) (fun i ↦ by simp [gradientStep_def]) k
