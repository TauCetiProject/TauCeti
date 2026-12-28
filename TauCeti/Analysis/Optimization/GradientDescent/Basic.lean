/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.LipschitzSmooth
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gradient descent with a fixed step size

Let `f` be a real function on a real Hilbert space. Gradient descent with step size `η` moves
from `x` to `gradientStep f η x = x - η • ∇ f x`, and its iterates from `x₀` are
`gradientDescent f η x₀ k = (gradientStep f η)^[k] x₀`.

For a `K`-smooth `f`, sufficient decrease at every iterate telescopes to
`η * (1 - K * η / 2) * ∑_{i < k} ‖∇ f (x i)‖ ^ 2 ≤ f x₀ - f (x k)`, for every real `η`. If moreover
`f` is bounded below by `m` and `0 < η` with `η * K < 2`, the squared gradient norms along the
iterates are summable, so the gradients tend to `0`, and their sum is at most
`(f x₀ - m) / (η * (1 - K * η / 2))`. For `η * K ≤ 1` this gives the familiar bounds
`∑_{i < k} ‖∇ f (x i)‖ ^ 2 ≤ 2 * (f x₀ - m) / η` and, for `k ≥ 1`, some `i < k` with
`‖∇ f (x i)‖ ^ 2 ≤ 2 * (f x₀ - m) / (η * k)`. No convexity is assumed: these are the guarantees of
gradient descent on a nonconvex smooth function.

## Main definitions

* `TauCeti.gradientStep`: one step `x ↦ x - η • ∇ f x` of gradient descent.
* `TauCeti.gradientDescent`: the iterates of gradient descent.

## Main statements

* `TauCeti.gradientStep_eq_self_of_gradient_eq_zero`, `IsLocalMin.gradientStep_eq_self`: a
  stationary point, in particular a local minimizer, is a fixed point of the gradient step for
  every step size.
* `TauCeti.LipschitzSmoothWith.apply_gradientStep_le_sub_mul`: sufficient decrease for a gradient
  step, `f (gradientStep f η x) ≤ f x - η * (1 - K * η / 2) * ‖∇ f x‖ ^ 2` for every real `η`.
* `TauCeti.div_two_le_mul_one_sub_mul_div_two`: for a nonnegative step with `η * K ≤ 1`,
  the sufficient decrease coefficient is at least `η / 2`.
* `TauCeti.LipschitzSmoothWith.apply_gradientStep_le`: for `0 ≤ η` with `η * K ≤ 1`, a gradient
  step decreases `f` by at least `η / 2 * ‖∇ f x‖ ^ 2`.
* `TauCeti.LipschitzSmoothWith.antitone_apply_gradientDescent`: for `0 ≤ η` with `η * K ≤ 2`, the
  values of `f` along gradient descent are nonincreasing.
* `TauCeti.gradientDescent_mul_sum_norm_gradient_sq_le`: the telescoped sufficient decrease.
* `TauCeti.gradientDescent_sum_norm_gradient_sq_le_of_mul_lt_two`,
  `TauCeti.gradientDescent_sum_norm_gradient_sq_le`: the bounds on the sum of the squared gradient
  norms, for `η * K < 2` and for `η * K ≤ 1`.
* `TauCeti.exists_norm_gradient_gradientDescent_sq_le`: the best squared gradient norm among the
  first `k` iterates is at most `2 * (f x₀ - m) / (η * k)`.
* `TauCeti.summable_norm_gradient_gradientDescent_sq`,
  `TauCeti.tendsto_gradient_gradientDescent`: summability of the squared gradient norms and
  convergence of the gradients to `0`.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, (1.2.20)–(1.2.22).
-/

public section

open Filter Finset Topology
open scoped NNReal InnerProductSpace Gradient

namespace TauCeti

/-- For a nonnegative step size `η` with `η * K ≤ 1`, the sufficient decrease coefficient
`η * (1 - η * K / 2)` is at least half the step size. -/
theorem div_two_le_mul_one_sub_mul_div_two {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {η K : 𝕜} (hη : 0 ≤ η) (hηK : η * K ≤ 1) :
    η / 2 ≤ η * (1 - η * K / 2) := by
  linarith only [mul_le_mul_of_nonneg_left hηK hη]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {f : E → ℝ} {η m : ℝ}

/-- One step of gradient descent with step size `η`: `x ↦ x - η • ∇ f x`. -/
noncomputable def gradientStep (f : E → ℝ) (η : ℝ) (x : E) : E := x - η • ∇ f x

/-- The `k`-th iterate of gradient descent on `f` with step size `η`, started at `x₀`. -/
noncomputable def gradientDescent (f : E → ℝ) (η : ℝ) (x₀ : E) (k : ℕ) : E :=
  (gradientStep f η)^[k] x₀

theorem gradientStep_def (f : E → ℝ) (η : ℝ) (x : E) : gradientStep f η x = x - η • ∇ f x :=
  (rfl)

theorem gradientDescent_def (f : E → ℝ) (η : ℝ) (x₀ : E) (k : ℕ) :
    gradientDescent f η x₀ k = (gradientStep f η)^[k] x₀ :=
  (rfl)

@[simp]
theorem gradientDescent_zero (f : E → ℝ) (η : ℝ) (x₀ : E) : gradientDescent f η x₀ 0 = x₀ :=
  (rfl)

@[simp]
theorem gradientDescent_succ (f : E → ℝ) (η : ℝ) (x₀ : E) (k : ℕ) :
    gradientDescent f η x₀ (k + 1) = gradientStep f η (gradientDescent f η x₀ k) := by
  rw [gradientDescent_def, gradientDescent_def, Function.iterate_succ_apply']

/-- Running gradient descent for `k + n` steps is running it for `k` steps from the `n`-th
iterate. -/
theorem gradientDescent_add (f : E → ℝ) (η : ℝ) (x₀ : E) (k n : ℕ) :
    gradientDescent f η x₀ (k + n) = gradientDescent f η (gradientDescent f η x₀ n) k := by
  simp only [gradientDescent_def, Function.iterate_add_apply]

/-- For a nonzero step size, the fixed points of the gradient step are the stationary points. -/
theorem gradientStep_eq_self_iff {x : E} (hη : η ≠ 0) : gradientStep f η x = x ↔ ∇ f x = 0 := by
  rw [gradientStep_def, sub_eq_self, smul_eq_zero, or_iff_right hη]

/-- A stationary point is a fixed point of the gradient step for every step size. -/
theorem gradientStep_eq_self_of_gradient_eq_zero {x : E} (hx : ∇ f x = 0) (η : ℝ) :
    gradientStep f η x = x := by
  rw [gradientStep_def, hx, smul_zero, sub_zero]

/-- A local minimizer is a fixed point of the gradient step for every step size: the gradient
vanishes there. No differentiability is assumed, since the gradient is `0` wherever `f` is not
differentiable. -/
theorem _root_.IsLocalMin.gradientStep_eq_self {x : E} (hx : IsLocalMin f x) (η : ℝ) :
    gradientStep f η x = x :=
  gradientStep_eq_self_of_gradient_eq_zero (gradient_eq_zero_iff.2 hx.fderiv_eq_zero) η

/-- **Sufficient decrease for a gradient step.** For a `K`-smooth function and every real step
size `η`, `f (gradientStep f η x) ≤ f x - η * (1 - K * η / 2) * ‖∇ f x‖ ^ 2`. -/
theorem LipschitzSmoothWith.apply_gradientStep_le_sub_mul (hf : LipschitzSmoothWith ℝ K f)
    (η : ℝ) (x : E) : f (gradientStep f η x) ≤ f x - η * (1 - K * η / 2) * ‖∇ f x‖ ^ 2 := by
  rw [gradientStep_def]
  exact hf.apply_sub_smul_gradient_le x η

/-- Sufficient decrease along gradient descent: for a `K`-smooth function and every real step
size `η`, each iterate decreases `f` by at least `η * (1 - K * η / 2)` times the squared gradient
norm at the previous iterate. -/
theorem LipschitzSmoothWith.apply_gradientDescent_succ_le_sub_mul
    (hf : LipschitzSmoothWith ℝ K f) (η : ℝ) (x₀ : E) (k : ℕ) :
    f (gradientDescent f η x₀ (k + 1)) ≤
      f (gradientDescent f η x₀ k) -
        η * (1 - K * η / 2) * ‖∇ f (gradientDescent f η x₀ k)‖ ^ 2 := by
  rw [gradientDescent_succ]
  exact hf.apply_gradientStep_le_sub_mul η _

/-- **Sufficient decrease for a short step.** For a `K`-smooth function, `0 ≤ η` and
`η * K ≤ 1`, the gradient step satisfies `f (gradientStep f η x) ≤ f x - η / 2 * ‖∇ f x‖ ^ 2`. -/
theorem LipschitzSmoothWith.apply_gradientStep_le (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η)
    (hηK : η * K ≤ 1) (x : E) : f (gradientStep f η x) ≤ f x - η / 2 * ‖∇ f x‖ ^ 2 := by
  have h := hf.apply_gradientStep_le_sub_mul η x
  rw [mul_comm (K : ℝ) η] at h
  exact h.trans (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (div_two_le_mul_one_sub_mul_div_two hη hηK) (sq_nonneg _)) _)

/-- For a `K`-smooth function, `0 ≤ η` and `η * K ≤ 2`, the values of `f` along gradient descent
are nonincreasing. -/
theorem LipschitzSmoothWith.antitone_apply_gradientDescent (hf : LipschitzSmoothWith ℝ K f)
    (hη : 0 ≤ η) (hηK : η * K ≤ 2) (x₀ : E) : Antitone fun k ↦ f (gradientDescent f η x₀ k) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have h := hf.apply_gradientDescent_succ_le_sub_mul η x₀ k
  have : 0 ≤ η * (1 - K * η / 2) * ‖∇ f (gradientDescent f η x₀ k)‖ ^ 2 :=
    mul_nonneg (mul_nonneg hη (by linarith)) (sq_nonneg _)
  linarith

/-- **Telescoped sufficient decrease.** For a `K`-smooth function and every real step size `η`,
`η * (1 - K * η / 2) * ∑_{i < k} ‖∇ f (x i)‖ ^ 2 ≤ f x₀ - f (x k)` along gradient descent. -/
theorem gradientDescent_mul_sum_norm_gradient_sq_le (hf : LipschitzSmoothWith ℝ K f) (η : ℝ)
    (x₀ : E) (k : ℕ) :
    η * (1 - K * η / 2) * ∑ i ∈ range k, ‖∇ f (gradientDescent f η x₀ i)‖ ^ 2 ≤
      f x₀ - f (gradientDescent f η x₀ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    linear_combination ih + hf.apply_gradientDescent_succ_le_sub_mul η x₀ k

/-- For a `K`-smooth function bounded below by `m`, `0 < η` and `η * K < 2`, the squared
gradient norms along gradient descent satisfy
`∑_{i < k} ‖∇ f (x i)‖ ^ 2 ≤ (f x₀ - m) / (η * (1 - K * η / 2))`. -/
theorem gradientDescent_sum_norm_gradient_sq_le_of_mul_lt_two (hf : LipschitzSmoothWith ℝ K f)
    (hm : ∀ y, m ≤ f y) (hη : 0 < η) (hηK : η * K < 2) (x₀ : E) (k : ℕ) :
    ∑ i ∈ range k, ‖∇ f (gradientDescent f η x₀ i)‖ ^ 2 ≤ (f x₀ - m) / (η * (1 - K * η / 2)) := by
  have hc : 0 < η * (1 - K * η / 2) := mul_pos hη (by linarith)
  rw [le_div_iff₀' hc]
  linarith [gradientDescent_mul_sum_norm_gradient_sq_le hf η x₀ k, hm (gradientDescent f η x₀ k)]

/-- For a `K`-smooth function bounded below by `m`, `0 < η` and `η * K ≤ 1`, the squared
gradient norms along gradient descent satisfy `∑_{i < k} ‖∇ f (x i)‖ ^ 2 ≤ 2 * (f x₀ - m) / η`. -/
theorem gradientDescent_sum_norm_gradient_sq_le (hf : LipschitzSmoothWith ℝ K f)
    (hm : ∀ y, m ≤ f y) (hη : 0 < η) (hηK : η * K ≤ 1) (x₀ : E) (k : ℕ) :
    ∑ i ∈ range k, ‖∇ f (gradientDescent f η x₀ i)‖ ^ 2 ≤ 2 * (f x₀ - m) / η := by
  refine (gradientDescent_sum_norm_gradient_sq_le_of_mul_lt_two hf hm hη (by linarith) x₀ k).trans
    ?_
  have h0 : 0 ≤ f x₀ - m := sub_nonneg.2 (hm x₀)
  rw [div_le_div_iff₀ (mul_pos hη (by linarith)) hη]
  nlinarith [mul_nonneg h0 (mul_nonneg hη.le (sub_nonneg.2 hηK))]

/-- **The rate of gradient descent on a smooth function.** For a `K`-smooth function bounded below
by `m`, `0 < η`, `η * K ≤ 1` and `k ≥ 1`, some iterate `x i` with `i < k` satisfies
`‖∇ f (x i)‖ ^ 2 ≤ 2 * (f x₀ - m) / (η * k)`. -/
theorem exists_norm_gradient_gradientDescent_sq_le (hf : LipschitzSmoothWith ℝ K f)
    (hm : ∀ y, m ≤ f y) (hη : 0 < η) (hηK : η * K ≤ 1) (x₀ : E) {k : ℕ} (hk : 1 ≤ k) :
    ∃ i < k, ‖∇ f (gradientDescent f η x₀ i)‖ ^ 2 ≤ 2 * (f x₀ - m) / (η * k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hle : ∑ i ∈ range k, ‖∇ f (gradientDescent f η x₀ i)‖ ^ 2 ≤
      ∑ _i ∈ range k, 2 * (f x₀ - m) / (η * k) := by
    refine (gradientDescent_sum_norm_gradient_sq_le hf hm hη hηK x₀ k).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    field_simp [hk'.ne']
  obtain ⟨i, hi, h⟩ := exists_le_of_sum_le (nonempty_range_iff.2 (by omega)) hle
  exact ⟨i, mem_range.1 hi, h⟩

/-- For a `K`-smooth function bounded below, `0 < η` and `η * K < 2`, the squared gradient norms
along gradient descent are summable. -/
theorem summable_norm_gradient_gradientDescent_sq (hf : LipschitzSmoothWith ℝ K f)
    (hm : ∀ y, m ≤ f y) (hη : 0 < η) (hηK : η * K < 2) (x₀ : E) :
    Summable fun i ↦ ‖∇ f (gradientDescent f η x₀ i)‖ ^ 2 :=
  summable_of_sum_range_le (fun _ ↦ sq_nonneg _) fun k ↦
    gradientDescent_sum_norm_gradient_sq_le_of_mul_lt_two hf hm hη hηK x₀ k

/-- For a `K`-smooth function bounded below, `0 < η` and `η * K < 2`, the gradients along
gradient descent tend to `0`. -/
theorem tendsto_gradient_gradientDescent (hf : LipschitzSmoothWith ℝ K f)
    (hm : ∀ y, m ≤ f y) (hη : 0 < η) (hηK : η * K < 2) (x₀ : E) :
    Tendsto (fun k ↦ ∇ f (gradientDescent f η x₀ k)) atTop (𝓝 0) := by
  have h := (summable_norm_gradient_gradientDescent_sq hf hm hη hηK x₀).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using h.sqrt

end TauCeti
