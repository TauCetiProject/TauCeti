/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Optimization.LipschitzSmooth

/-!
# Examples: the quadratic bounds of smooth functions are sharp

These examples test the constants in the inequalities satisfied by a `K`-smooth function:
the quadratic upper and lower bounds, sufficient decrease, and the gradient bound
`‖∇ f x‖ ^ 2 ≤ 2 * K * (f x - m)` below a lower bound `m`.

* For the quadratic `K / 2 * ‖x‖ ^ 2 + c` the upper bound, sufficient decrease at every step and
  the gradient bound at `m = c` are equalities. Its lower bound is strict at distinct points when
  `0 < K`: the lower bound is attained instead by `-K / 2 * ‖x‖ ^ 2 + c`, which is also
  `K`-smooth.
* An affine function `c + ⟪a, x⟫` is `0`-smooth, and for it both quadratic bounds and sufficient
  decrease are equalities. A `0`-smooth function that is bounded below has zero gradient, so an
  affine function is bounded below only when it is constant.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Lemma 1.2.3 and
  (1.2.19).
-/

open TauCeti
open scoped Gradient InnerProductSpace NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### The quadratic `K / 2 * ‖x‖ ^ 2 + c` -/

/-- For `K / 2 * ‖x‖ ^ 2 + c` the quadratic upper bound
`LipschitzSmoothWith.le_add_inner_gradient_add` is an equality, for every real `K`. -/
example {K c : ℝ} (x y : E) :
    let f : E → ℝ := fun z ↦ K / 2 * ‖z‖ ^ 2 + c
    f y = f x + ⟪∇ f x, y - x⟫_ℝ + K / 2 * ‖y - x‖ ^ 2 := by
  simp only [gradient_mul_norm_sq_add, real_inner_smul_left, norm_sub_sq_real, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring

/-- For `K / 2 * ‖x‖ ^ 2 + c` with `0 < K` the quadratic lower bound
`LipschitzSmoothWith.add_inner_gradient_sub_le` is strict at any two distinct points: the gap is
`K * ‖y - x‖ ^ 2`. -/
example {K c : ℝ} (hK : 0 < K) {x y : E} (hxy : x ≠ y) :
    let f : E → ℝ := fun z ↦ K / 2 * ‖z‖ ^ 2 + c
    f x + ⟪∇ f x, y - x⟫_ℝ - K / 2 * ‖y - x‖ ^ 2 < f y := by
  have hd : 0 < ‖y - x‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy.symm)) 2
  have hgap : 0 < K * ‖y - x‖ ^ 2 := mul_pos hK hd
  simp only [gradient_mul_norm_sq_add, real_inner_smul_left, norm_sub_sq_real, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm x y] at hgap ⊢
  linarith

/-- The function `-K / 2 * ‖x‖ ^ 2 + c` with `0 ≤ K` is `K`-smooth, and for it the quadratic
lower bound `LipschitzSmoothWith.add_inner_gradient_sub_le` is an equality. -/
example {K : ℝ≥0} {c : ℝ} (x y : E) :
    let f : E → ℝ := fun z ↦ -K / 2 * ‖z‖ ^ 2 + c
    LipschitzSmoothWith ℝ K f ∧ f x + ⟪∇ f x, y - x⟫_ℝ - K / 2 * ‖y - x‖ ^ 2 = f y := by
  refine ⟨by simpa using lipschitzSmoothWith_mul_norm_sq_add (E := E) (-K) c, ?_⟩
  simp only [gradient_mul_norm_sq_add, real_inner_smul_left, norm_sub_sq_real, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring

/-- For `K / 2 * ‖x‖ ^ 2 + c` sufficient decrease
`LipschitzSmoothWith.apply_sub_smul_gradient_le` is an equality at every step `η`: both sides
are `K / 2 * (1 - η * K) ^ 2 * ‖x‖ ^ 2 + c`. -/
example {K c : ℝ} (x : E) (η : ℝ) :
    let f : E → ℝ := fun z ↦ K / 2 * ‖z‖ ^ 2 + c
    f (x - η • ∇ f x) = f x - η * (1 - K * η / 2) * ‖∇ f x‖ ^ 2 := by
  have hx : x - η • K • x = (1 - η * K) • x := by rw [smul_smul, sub_smul, one_smul]
  simp only [gradient_mul_norm_sq_add, hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- For `K / 2 * ‖x‖ ^ 2 + c` the gradient bound `LipschitzSmoothWith.norm_gradient_sq_le` at the
lower bound `m = c` (the infimum when `0 ≤ K`) is an equality. -/
example {K c : ℝ} (x : E) :
    let f : E → ℝ := fun z ↦ K / 2 * ‖z‖ ^ 2 + c
    ‖∇ f x‖ ^ 2 = 2 * K * (f x - c) := by
  simp only [gradient_mul_norm_sq_add, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-! ### Affine functions -/

/-- The affine function `c + ⟪a, x⟫` is `0`-smooth, and for it both quadratic bounds,
`LipschitzSmoothWith.le_add_inner_gradient_add` and
`LipschitzSmoothWith.add_inner_gradient_sub_le` at `K = 0`, are equalities. -/
example (a : E) (c : ℝ) (x y : E) :
    let f : E → ℝ := fun z ↦ c + ⟪a, z⟫_ℝ
    LipschitzSmoothWith ℝ 0 f ∧
      f y = f x + ⟪∇ f x, y - x⟫_ℝ + (0 : ℝ≥0) / 2 * ‖y - x‖ ^ 2 ∧
      f x + ⟪∇ f x, y - x⟫_ℝ - (0 : ℝ≥0) / 2 * ‖y - x‖ ^ 2 = f y := by
  refine ⟨(ContinuousAffineMap.const ℝ E c +
    (innerSL ℝ a).toContinuousAffineMap).lipschitzSmoothWith, ?_, ?_⟩ <;>
  · simp only [gradient_const_add, gradient_inner_const_left, inner_sub_right, NNReal.coe_zero,
      zero_div, zero_mul, add_zero, sub_zero]
    ring

/-- For the `0`-smooth affine function `c + ⟪a, x⟫` sufficient decrease
`LipschitzSmoothWith.apply_sub_smul_gradient_le` at `K = 0` is an equality at every step `η`. -/
example (a : E) (c : ℝ) (x : E) (η : ℝ) :
    let f : E → ℝ := fun z ↦ c + ⟪a, z⟫_ℝ
    f (x - η • ∇ f x) = f x - η * (1 - (0 : ℝ≥0) * η / 2) * ‖∇ f x‖ ^ 2 := by
  simp only [gradient_const_add, gradient_inner_const_left, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, NNReal.coe_zero, zero_mul, zero_div,
    sub_zero, mul_one]
  ring

/-- A `0`-smooth function that is bounded below has zero gradient everywhere: this is the gradient
bound `LipschitzSmoothWith.norm_gradient_sq_le` at `K = 0`. -/
example {f : E → ℝ} {m : ℝ} (hf : LipschitzSmoothWith ℝ 0 f) (hm : ∀ y, m ≤ f y) (x : E) :
    ∇ f x = 0 := by
  simpa using hf.norm_gradient_sq_le hm x

/-- By the same gradient bound, an affine function `c + ⟪a, x⟫` is bounded below only when
`a = 0`. -/
example (a : E) (c : ℝ) : (∃ m, ∀ y, m ≤ c + ⟪a, y⟫_ℝ) ↔ a = 0 := by
  constructor
  · rintro ⟨m, hm⟩
    have hf : LipschitzSmoothWith ℝ 0 fun z : E ↦ c + ⟪a, z⟫_ℝ :=
      (ContinuousAffineMap.const ℝ E c + (innerSL ℝ a).toContinuousAffineMap).lipschitzSmoothWith
    simpa using hf.norm_gradient_sq_le hm 0
  · rintro rfl
    exact ⟨c, fun y ↦ by simp⟩
