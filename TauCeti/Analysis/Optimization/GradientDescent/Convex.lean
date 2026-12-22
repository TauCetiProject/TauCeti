/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.GradientDescent.Basic
import TauCeti.Analysis.Calculus.Gradient.LocalExtr
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.InnerProductSpace.Lipschitz
import TauCeti.Analysis.Optimization.ConvexSmooth
import TauCeti.Analysis.Optimization.GradientDescent.StrongConvex
import TauCeti.Analysis.Optimization.SubgradientMethod

/-!
# Gradient descent on convex smooth functions

Let `f` be a `K`-smooth function on a real Hilbert space. Write `x i` for the iterates of
gradient descent from `x₀` with fixed step size `η`. Suppose `0 < η`, `η * K ≤ 1` and `k ≥ 1`.
If `f` is convex on a set containing `u` and all `x i` with `i < k`, then

`f (x k) - f u ≤ ‖x₀ - u‖ ^ 2 / (2 * η * k)`.

The final point `x k` need not belong to this set. For globally convex `f`, the case `u = x⋆`
with `x⋆` a minimizer gives the `O(1/k)` bound on the suboptimality of the last iterate.

For globally convex `f`, `0 ≤ η` and `η * K ≤ 2`, the gradient step is nonexpansive, so the
distance of the iterates to each minimizer is nonincreasing.

## Main statements

* `ConvexOn.mul_apply_gradientStep_sub_le` bounds the scaled gap after one step by the
  difference of squared distances to `u`. This estimate also holds for `η = 0`.
* `TauCeti.sub_le_div_of_forall_mul_sub_le_sub`: the telescoping argument turning a one-step
  bound into the last-iterate `O(1 / k)` rate.
* `TauCeti.gradientDescent_convex_rate` gives the bound relative to `u`.
* `ConvexOn.lipschitzWith_gradientStep`: the gradient step of a convex `K`-smooth function is
  nonexpansive for `0 ≤ η` with `η * K ≤ 2`.
* `ConvexOn.antitone_norm_gradientDescent_sub`: the distance of the iterates to a minimizer is
  nonincreasing.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.14
  (including that the distance to a minimizer decreases along gradient descent).
* A. Beck, *First-order methods in optimization*, SIAM, 2017, Theorem 10.21 with `g = 0`
  for the constant in the bound at a minimizer.
-/

public section

open Finset TauCeti
open scoped NNReal Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {f : E → ℝ} {η : ℝ} {s : Set E}

/-- Let `f` be globally `K`-smooth and convex on a set `s` containing `x` and `u`. For `0 ≤ η` with
`η * K ≤ 1`, a gradient step from `x` to `y` satisfies
`2 * η * (f y - f u) ≤ ‖x - u‖ ^ 2 - ‖y - u‖ ^ 2`, even if `y` lies outside `s`. -/
theorem ConvexOn.mul_apply_gradientStep_sub_le (hc : ConvexOn ℝ s f)
    (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η) (hηK : η * K ≤ 1) {x u : E}
    (hx : x ∈ s) (hu : u ∈ s) :
    2 * η * (f (gradientStep f η x) - f u) ≤ ‖x - u‖ ^ 2 - ‖gradientStep f η x - u‖ ^ 2 := by
  have htan := hc.add_le_of_hasFDerivWithinAt hx hu
    (hf.differentiable x).hasFDerivAt.hasFDerivWithinAt
  rw [← inner_gradient_left] at htan
  have hdist := norm_sub_smul_sub_sq_le hη htan
  rw [← gradientStep_def] at hdist
  linear_combination hdist + 2 * η * hf.apply_gradientStep_le hη hηK x

/-- **The gradient step of a convex smooth function is nonexpansive.** For a convex `K`-smooth
function, `0 ≤ η` and `η * K ≤ 2`, the map `gradientStep f η` is `1`-Lipschitz. -/
theorem ConvexOn.lipschitzWith_gradientStep (hc : ConvexOn ℝ Set.univ f)
    (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η) (hηK : η * K ≤ 2) :
    LipschitzWith 1 (gradientStep f η) := by
  simpa using (strongConvexOn_zero.2 hc).lipschitzWith_gradientStep hf.differentiable
    (lipschitzWith_of_norm_sub_sq_le_mul_inner_sub (hc.norm_gradient_sub_sq_le_mul_inner hf))
    hη (by simpa using hηK)

/-- **Fejér monotonicity of gradient descent.** For a convex `K`-smooth function with a minimizer
`xstar`, `0 ≤ η` and `η * K ≤ 2`, the distance of the iterates of gradient descent to `xstar` is
nonincreasing. -/
theorem ConvexOn.antitone_norm_gradientDescent_sub (hc : ConvexOn ℝ Set.univ f)
    (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η) (hηK : η * K ≤ 2) {xstar : E}
    (hmin : ∀ y, f xstar ≤ f y) (x₀ : E) :
    Antitone fun k ↦ ‖gradientDescent f η x₀ k - xstar‖ := by
  have hz := (hc.gradient_eq_zero_iff_isMinOn Filter.univ_mem (hf.differentiable xstar)).2
    (isMinOn_univ_iff.2 hmin)
  have hfix : gradientStep f η xstar = xstar := by rw [gradientStep_def, hz, smul_zero, sub_zero]
  refine antitone_nat_of_succ_le fun k ↦ ?_
  simpa [hfix] using
    (hc.lipschitzWith_gradientStep hf hη hηK).norm_sub_le (gradientDescent f η x₀ k) xstar

namespace TauCeti

/-- **The last-iterate rate from a one-step bound.** Let `a i` be the objective values along a
sequence of iterates, `d i` their squared distances to a comparison point with objective value
`c`, and `0 < η`. If, for every `i < k`, `2 * η * (a (i + 1) - c) ≤ d i - d (i + 1)` and
`a k ≤ a (i + 1)`, and `0 ≤ d k`, then for `k ≥ 1`, `a k - c ≤ d 0 / (2 * η * k)`. This is the
telescoping argument behind the `O(1 / k)` rate of `TauCeti.gradientDescent_convex_rate`. -/
theorem sub_le_div_of_forall_mul_sub_le_sub {a d : ℕ → ℝ} {c : ℝ} {k : ℕ} (hη : 0 < η)
    (hk : 1 ≤ k) (hd : 0 ≤ d k) (hlast : ∀ i < k, a k ≤ a (i + 1))
    (hstep : ∀ i < k, 2 * η * (a (i + 1) - c) ≤ d i - d (i + 1)) :
    a k - c ≤ d 0 / (2 * η * k) := by
  have h (i : ℕ) (hi : i ∈ range k) : 2 * η * (a k - c) ≤ d i - d (i + 1) := by
    have hik := mem_range.mp hi
    grw [hlast i hik]
    exact hstep i hik
  have hsum := (range k).card_nsmul_le_sum _ _ h
  simp only [card_range, nsmul_eq_mul, sum_range_sub'] at hsum
  rw [le_div_iff₀' (by positivity)]
  linear_combination hsum + hd

/-- For a `K`-smooth function `f`, take `k ≥ 1` steps of gradient descent from `x₀` with
`0 < η` and `η * K ≤ 1`. If `f` is convex on a set containing `u` and every iterate of index
`i < k`, then the final objective gap relative to `u` is at most `‖x₀ - u‖ ^ 2 / (2 * η * k)`.
Taking `s = Set.univ` and `u = x⋆` for a minimizer `x⋆` gives
`f (gradientDescent f η x₀ k) - f x⋆ ≤ ‖x₀ - x⋆‖ ^ 2 / (2 * η * k)`. -/
theorem gradientDescent_convex_rate (hf : LipschitzSmoothWith ℝ K f)
    (hc : ConvexOn ℝ s f) (hη : 0 < η) (hηK : η * K ≤ 1) {x₀ u : E} {k : ℕ} (hk : 1 ≤ k)
    (hx : ∀ i < k, gradientDescent f η x₀ i ∈ s) (hu : u ∈ s) :
    f (gradientDescent f η x₀ k) - f u ≤ ‖x₀ - u‖ ^ 2 / (2 * η * k) := by
  have hanti := hf.antitone_apply_gradientDescent hη.le (hηK.trans one_le_two) x₀
  have h := sub_le_div_of_forall_mul_sub_le_sub (a := fun i ↦ f (gradientDescent f η x₀ i))
    (c := f u) (d := fun i ↦ ‖gradientDescent f η x₀ i - u‖ ^ 2) hη hk (sq_nonneg _)
    (fun i hi ↦ hanti (Nat.succ_le_of_lt hi)) fun i hi ↦ by
      simpa only [gradientDescent_succ] using
        hc.mul_apply_gradientStep_sub_le hf hη.le hηK (hx i hi) hu
  rwa [gradientDescent_zero] at h

end TauCeti

end
