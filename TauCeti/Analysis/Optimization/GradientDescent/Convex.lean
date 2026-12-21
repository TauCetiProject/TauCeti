/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.GradientDescent.Basic
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Optimization.SubgradientMethod

/-!
# Gradient descent on convex smooth functions

Let `f` be a `K`-smooth function on a real Hilbert space. Write `x i` for the iterates of
gradient descent from `x₀` with fixed step size `η`. Suppose `0 < η`, `η * K ≤ 1` and `k ≥ 1`.
If `f` is convex on a set containing `u` and all `x i` with `i < k`, then

`f (x k) - f u ≤ ‖x₀ - u‖ ^ 2 / (2 * η * k)`.

The final point `x k` need not belong to this set. For globally convex `f`, the case `u = x⋆`
with `x⋆` a minimizer gives the `O(1/k)` bound on the suboptimality of the last iterate.

## Main statements

* `ConvexOn.mul_apply_gradientStep_sub_le` bounds the scaled gap after one step by the
  difference of squared distances to `u`. This estimate also holds for `η = 0`.
* `TauCeti.gradientDescent_convex_rate` gives the bound relative to `u`.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Theorem 2.1.14.
* A. Beck, *First-order methods in optimization*, SIAM, 2017, Theorem 10.21 with `g = 0`
  for the constant in the bound at a minimizer.
-/

public section

open Finset TauCeti
open scoped NNReal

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

namespace TauCeti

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
  let x := gradientDescent f η x₀
  have hstep (i : ℕ) (hi : i ∈ range k) :
      2 * η * (f (x k) - f u) ≤ ‖x i - u‖ ^ 2 - ‖x (i + 1) - u‖ ^ 2 := by
    have hik := mem_range.mp hi
    have hlast : f (x k) ≤ f (x (i + 1)) := hanti (Nat.succ_le_of_lt hik)
    grw [hlast]
    simpa only [x, gradientDescent_succ] using
      hc.mul_apply_gradientStep_sub_le hf hη.le hηK (hx i hik) hu
  have hsum := (range k).card_nsmul_le_sum _ _ hstep
  simp only [card_range, nsmul_eq_mul, sum_range_sub', x, gradientDescent_zero] at hsum
  rw [le_div_iff₀' (by positivity)]
  linear_combination hsum + sq_nonneg ‖gradientDescent f η x₀ k - u‖

end TauCeti

end
