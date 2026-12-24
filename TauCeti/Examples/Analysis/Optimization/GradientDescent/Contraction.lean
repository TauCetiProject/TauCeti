/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.MetricSpace.Contracting
public import TauCeti.Analysis.Optimization.DiagonalQuadratic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Examples: the contraction constant of the gradient step

Let `f` be `μ`-strongly convex and `K`-smooth on a real Hilbert space, with `0 < μ ≤ K`, and let
`0 < α` with `α * K < 2`. Then the gradient step `x ↦ x - α • ∇ f x` is a contraction with constant
`max |1 - α * μ| |1 - α * K|`. Grazzi, Franceschi, Pontil and Salzo 2020, Appendix B, state this
without proof for `C²` functions on `ℝᵈ`. This file checks that this constant is sharp and that
neither `α * K < 2` nor `μ ≤ K` can be dropped.

* On the quadratic `(x₀ ^ 2 + 4 * x₁ ^ 2) / 2`, which is `1`-strongly convex and `4`-smooth, the
  gradient step of size `α` is `c`-Lipschitz exactly when `max |1 - α| |1 - 4 * α| ≤ c`, for every
  `α` (`lipschitzWith_gradientStep_euclideanDiagonalQuadratic_one_four_iff`). So the constant of
  the contraction theorem is the exact Lipschitz constant: `7 / 8, 3 / 4, 3 / 5, 4 / 5` for
  `α = 1 / 8, 1 / 4, 2 / 5, 9 / 20`.
  The last step size lies outside the range `α * (μ + K) ≤ 2` of
  `StrongConvexOn.lipschitzWith_gradientStep`.
* At `α = 1 / 2 = 2 / K` the exact Lipschitz constant is `1`, so the step is not a contraction.
* For the family `g l w = w ^ 2 / 2 - l * w` on `ℝ` (`μ = K = 1`), whose minimizer is `w l = l`,
  the iterates of gradient descent from `0` are `(1 - (1 - α) ^ t) * l`
  (`gradientDescent_sq_div_two_sub_mul`), so their derivatives in `l` are `1 - (1 - α) ^ t`
  (`hasDerivAt_gradientDescent_sq_div_two_sub_mul`). For `0 < α < 2` they tend to `1`, the
  derivative of the minimizer (`tendsto_deriv_gradientDescent_sq_div_two_sub_mul`). For `α = 2`
  they are `2, 0, 2, 0, …` and for `α = 3` they are `3, -3, 9, -15, …`, and they do not converge
  (`not_tendsto_deriv_gradientDescent_sq_div_two_sub_mul`).
* In the zero space every function is `μ`-strongly convex and `K`-smooth for all `μ` and `K`. For
  `μ = 3`, `K = 1` and `α = 1` the constant is `2`, and no map is a contraction with constant `2`.

All declarations are in the namespace `TauCeti.Examples.GradientStepContraction`.

## References

* R. Grazzi, L. Franceschi, M. Pontil, S. Salzo, *On the iteration complexity of hypergradient
  computation*, ICML 2020, arXiv:2006.16218v2, Appendix B.
-/

public section

open Filter Topology
open scoped NNReal Gradient

namespace TauCeti.Examples.GradientStepContraction

/-! ### Sharpness on the quadratic `(x₀ ^ 2 + 4 * x₁ ^ 2) / 2` -/

/-- On `(x₀ ^ 2 + 4 * x₁ ^ 2) / 2`, the gradient step of size `α` is `c`-Lipschitz exactly when
`max |1 - α * 1| |1 - α * 4| ≤ c`. This function is `1`-strongly convex
(`TauCeti.strongConvexOn_euclideanDiagonalQuadratic`) and `4`-smooth
(`TauCeti.lipschitzSmoothWith_euclideanDiagonalQuadratic`), so the constant
`max |1 - α * μ| |1 - α * K|` is the exact Lipschitz constant of the step, for every `α`. -/
theorem lipschitzWith_gradientStep_euclideanDiagonalQuadratic_one_four_iff {α : ℝ} {c : ℝ≥0} :
    LipschitzWith c (gradientStep (euclideanDiagonalQuadratic ![1, 4]) α) ↔
      max |1 - α * 1| |1 - α * 4| ≤ c := by
  rw [lipschitzWith_gradientStep_euclideanDiagonalQuadratic_iff, Fin.forall_fin_two, max_le_iff]
  simp

/-- At `α = 1 / 8` the exact Lipschitz constant is `max (7 / 8) (1 / 2) = 7 / 8`. -/
example {c : ℝ≥0} :
    LipschitzWith c (gradientStep (euclideanDiagonalQuadratic ![1, 4]) (1 / 8)) ↔
      7 / 8 ≤ (c : ℝ) := by
  rw [lipschitzWith_gradientStep_euclideanDiagonalQuadratic_one_four_iff]
  norm_num [abs_of_pos]

/-- At `α = 1 / 4` the exact Lipschitz constant is `max (3 / 4) 0 = 3 / 4`. -/
example {c : ℝ≥0} :
    LipschitzWith c (gradientStep (euclideanDiagonalQuadratic ![1, 4]) (1 / 4)) ↔
      3 / 4 ≤ (c : ℝ) := by
  rw [lipschitzWith_gradientStep_euclideanDiagonalQuadratic_one_four_iff]
  norm_num [abs_of_pos]

/-- At `α = 2 / 5 = 2 / (μ + K)` the exact Lipschitz constant is `max (3 / 5) (3 / 5) = 3 / 5`. -/
example {c : ℝ≥0} :
    LipschitzWith c (gradientStep (euclideanDiagonalQuadratic ![1, 4]) (2 / 5)) ↔
      3 / 5 ≤ (c : ℝ) := by
  rw [lipschitzWith_gradientStep_euclideanDiagonalQuadratic_one_four_iff]
  norm_num [abs_of_pos, abs_of_neg]

/-- At `α = 9 / 20` the exact Lipschitz constant is `max (11 / 20) (4 / 5) = 4 / 5`. -/
example {c : ℝ≥0} :
    LipschitzWith c (gradientStep (euclideanDiagonalQuadratic ![1, 4]) (9 / 20)) ↔
      4 / 5 ≤ (c : ℝ) := by
  rw [lipschitzWith_gradientStep_euclideanDiagonalQuadratic_one_four_iff]
  norm_num [abs_of_pos, abs_of_neg]

/-- The step size `9 / 20` violates the hypothesis `α * (μ + K) ≤ 2` of
`StrongConvexOn.lipschitzWith_gradientStep`, yet the step is a contraction with constant `4 / 5`. -/
example : 2 < (9 / 20 : ℝ) * (1 + 4) ∧
    ContractingWith (4 / 5) (gradientStep (euclideanDiagonalQuadratic ![1, 4]) (9 / 20)) := by
  refine ⟨by norm_num, by norm_num,
    lipschitzWith_gradientStep_euclideanDiagonalQuadratic_one_four_iff.2 ?_⟩
  norm_num [abs_of_pos, abs_of_neg]

/-! ### The step `α = 2 / K = 1 / 2` -/

/-- At `α = 1 / 2 = 2 / K` the exact Lipschitz constant is `max (1 / 2) 1 = 1`. -/
example {c : ℝ≥0} :
    LipschitzWith c (gradientStep (euclideanDiagonalQuadratic ![1, 4]) (1 / 2)) ↔
      1 ≤ (c : ℝ) := by
  rw [lipschitzWith_gradientStep_euclideanDiagonalQuadratic_one_four_iff]
  norm_num [abs_of_pos, abs_of_neg]

/-- At `α = 1 / 2 = 2 / K` the gradient step is not a contraction, for any constant. -/
example (c : ℝ≥0) :
    ¬ ContractingWith c (gradientStep (euclideanDiagonalQuadratic ![1, 4]) (1 / 2)) := by
  rintro ⟨hc, hL⟩
  have h := lipschitzWith_gradientStep_euclideanDiagonalQuadratic_one_four_iff.1 hL
  norm_num [abs_of_pos, abs_of_neg] at h
  exact absurd hc (not_lt.2 (by exact_mod_cast h))

/-! ### Iterates of a parametrized family -/

/-- The gradient step on `w ↦ w ^ 2 / 2 - l * w` is `w ↦ w - α * (w - l)`. -/
theorem gradientStep_sq_div_two_sub_mul (l α w : ℝ) :
    gradientStep (fun v : ℝ ↦ v ^ 2 / 2 - l * v) α w = w - α * (w - l) := by
  have h : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2 - l * v) (w - l) w := by
    refine HasDerivAt.congr_deriv
      (HasDerivAt.sub ((hasDerivAt_pow 2 w).div_const 2) ((hasDerivAt_id' w).const_mul l)) ?_
    ring
  rw [gradientStep_def, h.hasGradientAt'.gradient, smul_eq_mul]

/-- The minimizer of `w ↦ w ^ 2 / 2 - l * w` is `l`. -/
theorem isMinOn_sq_div_two_sub_mul (l : ℝ) :
    IsMinOn (fun v : ℝ ↦ v ^ 2 / 2 - l * v) Set.univ l :=
  isMinOn_univ_iff.2 fun v ↦ by nlinarith [sq_nonneg (v - l)]

/-- Gradient descent from `0` with step size `α` on `w ↦ w ^ 2 / 2 - l * w` reaches
`(1 - (1 - α) ^ t) * l` after `t` steps. -/
theorem gradientDescent_sq_div_two_sub_mul (l α : ℝ) (t : ℕ) :
    gradientDescent (fun v : ℝ ↦ v ^ 2 / 2 - l * v) α 0 t = (1 - (1 - α) ^ t) * l := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [gradientDescent_succ, ih, gradientStep_sq_div_two_sub_mul]
    ring

/-- The derivative in `l` of the `t`-th iterate of gradient descent from `0` on
`w ↦ w ^ 2 / 2 - l * w` is `1 - (1 - α) ^ t`. -/
theorem hasDerivAt_gradientDescent_sq_div_two_sub_mul (α l : ℝ) (t : ℕ) :
    HasDerivAt (fun l' ↦ gradientDescent (fun v : ℝ ↦ v ^ 2 / 2 - l' * v) α 0 t)
      (1 - (1 - α) ^ t) l := by
  simp_rw [gradientDescent_sq_div_two_sub_mul]
  simpa using (hasDerivAt_id' l).const_mul (1 - (1 - α) ^ t)

/-- For `0 < α < 2`, the derivatives in `l` of the iterates of gradient descent from `0` on
`w ↦ w ^ 2 / 2 - l * w` tend to `1`, the derivative of the minimizer `l ↦ l`
(`isMinOn_sq_div_two_sub_mul`). -/
theorem tendsto_deriv_gradientDescent_sq_div_two_sub_mul {α : ℝ} (h₀ : 0 < α) (h₂ : α < 2)
    (l : ℝ) :
    Tendsto (fun t ↦ deriv (fun l' ↦ gradientDescent (fun v : ℝ ↦ v ^ 2 / 2 - l' * v) α 0 t) l)
      atTop (𝓝 1) := by
  simp_rw [(hasDerivAt_gradientDescent_sq_div_two_sub_mul α l _).deriv]
  have h : Tendsto (fun t : ℕ ↦ (1 - α) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff.2 (abs_lt.2 ⟨by linarith, by linarith⟩)
  simpa using h.const_sub 1

/-- A real geometric sequence `r ^ t` with `r ≠ 1` and `1 ≤ |r|` has no limit: a limit `M` would
be a fixed point of `(r * ·)`, so `M = 0`, while `1 ≤ |r ^ t|`. -/
private theorem not_tendsto_pow_of_one_le_abs {r : ℝ} (hr : r ≠ 1) (h : 1 ≤ |r|) (M : ℝ) :
    ¬ Tendsto (fun t : ℕ ↦ r ^ t) atTop (𝓝 M) := by
  intro hM
  have hfix : r * M = M := isFixedPt_of_tendsto_iterate (f := (r * ·)) (x := 1)
    (by simpa only [mul_left_iterate_apply_one] using hM) (by fun_prop)
  have hM0 : M = 0 :=
    (mul_eq_zero.1 (by linear_combination hfix : (r - 1) * M = 0)).resolve_left
      (sub_ne_zero.2 hr)
  rw [hM0, tendsto_pow_atTop_nhds_zero_iff] at hM
  exact absurd h (not_le.2 hM)

/-- If `α ≠ 0` and `1 ≤ |1 - α|`, which holds for every `α ≥ 2`, the derivatives in `l` of the
iterates of gradient descent from `0` on `w ↦ w ^ 2 / 2 - l * w` do not converge. -/
theorem not_tendsto_deriv_gradientDescent_sq_div_two_sub_mul {α : ℝ} (hα : α ≠ 0)
    (h : 1 ≤ |1 - α|) (l L : ℝ) :
    ¬ Tendsto (fun t ↦ deriv (fun l' ↦ gradientDescent (fun v : ℝ ↦ v ^ 2 / 2 - l' * v) α 0 t) l)
      atTop (𝓝 L) := by
  simp_rw [(hasDerivAt_gradientDescent_sq_div_two_sub_mul α l _).deriv]
  exact fun hL ↦ not_tendsto_pow_of_one_le_abs (by simpa using hα) h (1 - L)
    (by simpa using hL.const_sub 1)

/-- For `α = 2` the derivatives in `l` of the first four iterates are `2, 0, 2, 0`. -/
example (l : ℝ) : (List.range 4).map (fun t ↦
    deriv (fun l' ↦ gradientDescent (fun v : ℝ ↦ v ^ 2 / 2 - l' * v) 2 0 (t + 1)) l) =
      [2, 0, 2, 0] := by
  simp only [(hasDerivAt_gradientDescent_sq_div_two_sub_mul _ l _).deriv]
  simp [List.range_succ]
  norm_num

/-- For `α = 3` the derivatives in `l` of the first four iterates are `3, -3, 9, -15`, and that
of the tenth is `-1023`. -/
example (l : ℝ) : (List.range 4).map (fun t ↦
    deriv (fun l' ↦ gradientDescent (fun v : ℝ ↦ v ^ 2 / 2 - l' * v) 3 0 (t + 1)) l) =
      [3, -3, 9, -15] ∧
    deriv (fun l' ↦ gradientDescent (fun v : ℝ ↦ v ^ 2 / 2 - l' * v) 3 0 10) l = -1023 := by
  simp only [(hasDerivAt_gradientDescent_sq_div_two_sub_mul _ l _).deriv]
  simp [List.range_succ]
  norm_num

/-- For `α = 2` and `α = 3` the derivatives in `l` of the iterates do not converge. -/
example (l L : ℝ) :
    ¬ Tendsto (fun t ↦ deriv (fun l' ↦ gradientDescent (fun v : ℝ ↦ v ^ 2 / 2 - l' * v) 2 0 t) l)
      atTop (𝓝 L) ∧
    ¬ Tendsto (fun t ↦ deriv (fun l' ↦ gradientDescent (fun v : ℝ ↦ v ^ 2 / 2 - l' * v) 3 0 t) l)
      atTop (𝓝 L) :=
  ⟨not_tendsto_deriv_gradientDescent_sq_div_two_sub_mul two_ne_zero (by norm_num) l L,
    not_tendsto_deriv_gradientDescent_sq_div_two_sub_mul three_ne_zero
      (by norm_num [abs_of_neg]) l L⟩

/-! ### The zero space -/

/-- In the zero space every function is `3`-strongly convex and `1`-smooth, while
`max |1 - 1 * 3| |1 - 1 * 1| = 2` and no map is a contraction with constant `2`. So the
contraction theorem needs `μ ≤ K`. -/
example (f : EuclideanSpace ℝ (Fin 0) → ℝ) :
    StrongConvexOn Set.univ 3 f ∧ LipschitzSmoothWith ℝ 1 f ∧
      max |1 - (1 : ℝ) * 3| |1 - (1 : ℝ) * 1| = 2 ∧ ¬ ContractingWith 2 (gradientStep f 1) := by
  have hf : f = fun _ ↦ f 0 := funext fun x ↦ congrArg f (Subsingleton.elim x 0)
  refine ⟨?_, ?_, by norm_num [abs_of_neg], fun h ↦ absurd h.1 (by norm_num)⟩
  · rw [strongConvexOn_iff_convex, hf]
    simpa [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))] using
      (convexOn_const (f 0) convex_univ :
        ConvexOn ℝ Set.univ fun _ : EuclideanSpace ℝ (Fin 0) ↦ f 0)
  · rw [hf]
    exact (lipschitzSmoothWith_const (f 0)).mono zero_le_one

end TauCeti.Examples.GradientStepContraction
