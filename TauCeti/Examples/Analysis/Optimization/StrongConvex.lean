/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Function.Minimizer

/-!
# Examples: strongly convex functions and their minimizers

These examples test the inequalities of strongly convex functions and the hypotheses of the
existence theorem for their minimizers.

* The quadratic `μ / 2 * ‖x‖ ^ 2` is `μ`-strongly convex, and for it strong monotonicity of the
  gradient, quadratic growth around `0`, and the gradient domination inequality
  `2 * μ * (f x - f 0) ≤ ‖∇ f x‖ ^ 2` are all equalities. These identities hold for every real
  `μ`; for `0 ≤ μ` the point `0` is the minimizer.
* The positive modulus in `StrongConvexOn.existsUnique_isMinOn` cannot be dropped: with modulus
  `0`, uniqueness fails for the zero function on a nontrivial space, and existence fails for
  `Real.exp`, which is continuous and convex with no minimizer.
* Differentiability is not needed: `|x| + x ^ 2 / 2` is continuous and `1`-strongly convex, is not
  differentiable at `0`, and `0` is its unique minimizer.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorems 2.1.10 and
  2.1.12.
-/

open Set Real TauCeti
open scoped Gradient InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The quadratic `μ / 2 * ‖x‖ ^ 2` -/

/-- The quadratic `μ / 2 * ‖x‖ ^ 2` is `μ`-strongly convex. -/
example (μ : ℝ) : StrongConvexOn univ μ fun x : E ↦ μ / 2 * ‖x‖ ^ 2 := by
  rw [strongConvexOn_iff_convex]
  simpa using convexOn_const (0 : ℝ) convex_univ

variable [CompleteSpace E]

/-- For `μ / 2 * ‖x‖ ^ 2` strong monotonicity of the gradient,
`StrongConvexOn.le_inner_gradient_sub_of_differentiableAt`, is an equality. -/
example (μ : ℝ) (x y : E) :
    let f : E → ℝ := fun z ↦ μ / 2 * ‖z‖ ^ 2
    μ * ‖x - y‖ ^ 2 = ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  have h := gradient_mul_norm_sq_add (E := E) μ 0
  simp only [add_zero] at h
  simp only [h, ← smul_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]

omit [CompleteSpace E] in
/-- For `μ / 2 * ‖x‖ ^ 2` quadratic growth around `0`, which is the minimizer when `0 ≤ μ`,
`StrongConvexOn.mul_norm_sub_sq_le_sub_of_isMinOn`, is an equality. -/
example (μ : ℝ) (x : E) :
    let f : E → ℝ := fun z ↦ μ / 2 * ‖z‖ ^ 2
    μ / 2 * ‖0 - x‖ ^ 2 = f x - f 0 := by
  simp

/-- For `μ / 2 * ‖x‖ ^ 2` the gradient domination inequality
`StrongConvexOn.mul_sub_le_norm_sq_of_hasFDerivWithinAt`, compared with `0`, is an equality. -/
example (μ : ℝ) (x : E) :
    let f : E → ℝ := fun z ↦ μ / 2 * ‖z‖ ^ 2
    2 * μ * (f x - f 0) = ‖∇ f x‖ ^ 2 := by
  have h := gradient_mul_norm_sq_add (E := E) μ 0
  simp only [add_zero] at h
  simp only [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_zero]
  ring

/-! ### The modulus must be positive -/

omit [CompleteSpace E] in
/-- With modulus `0` the minimizer need not be unique: the zero function is `0`-strongly convex,
and on a nontrivial space it has more than one minimizer. -/
example [Nontrivial E] :
    StrongConvexOn univ 0 (0 : E → ℝ) ∧ ¬ ∃! x, x ∈ univ ∧ IsMinOn (0 : E → ℝ) univ x := by
  refine ⟨strongConvexOn_zero.2 (convexOn_const 0 convex_univ), ?_⟩
  rintro ⟨x, -, hx⟩
  obtain ⟨y, hy⟩ := exists_ne x
  exact hy (hx y ⟨mem_univ y, fun z _ ↦ le_rfl⟩)

/-- With modulus `0` a minimizer need not exist: the exponential is continuous and `0`-strongly
convex, and has no minimizer. -/
example : StrongConvexOn univ 0 exp ∧ ¬ ∃ x, IsMinOn exp univ x := by
  refine ⟨strongConvexOn_zero.2 convexOn_exp, ?_⟩
  rintro ⟨x, hx⟩
  have h := isMinOn_iff.1 hx (x - 1) (mem_univ _)
  rw [exp_le_exp] at h
  linarith

/-! ### A nondifferentiable strongly convex function -/

/-- The function `|x| + x ^ 2 / 2` is `1`-strongly convex and not differentiable at `0`, and
`StrongConvexOn.existsUnique_isMinOn` applies to it, since it is continuous: its unique minimizer
is `0`. -/
example :
    let f : ℝ → ℝ := fun x ↦ |x| + x ^ 2 / 2
    StrongConvexOn univ 1 f ∧ ¬ DifferentiableAt ℝ f 0 ∧ ∀ x, IsMinOn f univ x ↔ x = 0 := by
  intro f
  have hs : StrongConvexOn univ 1 f := by
    rw [strongConvexOn_iff_convex]
    convert (convexOn_univ_norm : ConvexOn ℝ univ (norm : ℝ → ℝ)) using 1
    funext x
    rw [Real.norm_eq_abs, sq_abs]
    ring
  refine ⟨hs, fun h ↦ ?_, fun x ↦ ?_⟩
  · refine not_differentiableAt_abs_zero ?_
    convert h.sub ((differentiableAt_id.pow 2).div_const 2) using 1
    funext x
    simp [f]
  · have hc : Continuous f := by fun_prop
    obtain ⟨z, -, hz⟩ := hs.existsUnique_isMinOn one_pos isComplete_univ univ_nonempty
      (hc.lowerSemicontinuous.lowerSemicontinuousOn univ)
    have h0 : IsMinOn f univ 0 := isMinOn_univ_iff.2 fun y ↦ by
      simp only [f, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
        add_zero]
      positivity
    have hz0 : 0 = z := hz 0 ⟨mem_univ 0, h0⟩
    exact ⟨fun hx ↦ (hz x ⟨mem_univ x, hx⟩).trans hz0.symm, fun hx ↦ hx ▸ h0⟩
