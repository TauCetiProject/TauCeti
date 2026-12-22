/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination

/-!
# The derivative of a solution of a quadratic equation

Let `f` solve the quadratic equation `c f(w)² + (w - b) f(w) + 1 = 0` near `w₀` and be
differentiable at `w₀`. Differentiating the equation gives
`f'(w₀) (2 c f(w₀) + (w₀ - b)) = -f(w₀)`. The factor `2 c f(w₀) + (w₀ - b)` cannot vanish: if it
did, `f(w₀)` would vanish too, against the equation at `w₀`. So `f'(w₀)` is determined by
`f(w₀)`. This is how the derivative of the resolvent transform of the semicircle law is computed,
both off the real axis and on the real axis off the support.

## Main results

* `HasDerivAt.mul_eq_neg_of_quadratic_eq_zero`: the differentiated equation
  `f'(w₀) (2 c f(w₀) + (w₀ - b)) = -f(w₀)`.
* `HasDerivAt.two_mul_mul_add_sub_ne_zero_of_quadratic_eq_zero`: the factor
  `2 c f(w₀) + (w₀ - b)` does not vanish.
* `HasDerivAt.eq_neg_div_of_quadratic_eq_zero`: `f'(w₀) = -f(w₀) / (2 c f(w₀) + (w₀ - b))`.
-/

public section

open Filter Topology

/-- If `f` solves the quadratic `c f(w)² + (w - b) f(w) + 1 = 0` near `w₀` and has derivative
`f'` at `w₀`, then differentiating the equation gives `f' (2 c f(w₀) + (w₀ - b)) = -f(w₀)`. -/
theorem HasDerivAt.mul_eq_neg_of_quadratic_eq_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {f' b c w₀ : 𝕜} (hf : HasDerivAt f f' w₀)
    (hq : ∀ᶠ w in 𝓝 w₀, c * (f w * f w) + (w - b) * f w + 1 = 0) :
    f' * (2 * c * f w₀ + (w₀ - b)) = -f w₀ := by
  have hΦ := ((hf.mul hf).const_mul c).add (((hasDerivAt_id' w₀).sub_const b).mul hf)
    |>.add_const 1
  have h0 : HasDerivAt (fun w ↦ c * (f w * f w) + (w - b) * f w + 1) 0 w₀ :=
    (hasDerivAt_const w₀ (0 : 𝕜)).congr_of_eventuallyEq hq
  linear_combination hΦ.unique h0

/-- If `f` solves the quadratic `c f(w)² + (w - b) f(w) + 1 = 0` near `w₀` and is differentiable
at `w₀`, then the factor `2 c f(w₀) + (w₀ - b)` does not vanish: otherwise the differentiated
equation would force `f(w₀) = 0`, against the quadratic at `w₀`. -/
theorem HasDerivAt.two_mul_mul_add_sub_ne_zero_of_quadratic_eq_zero {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {f : 𝕜 → 𝕜} {f' b c w₀ : 𝕜} (hf : HasDerivAt f f' w₀)
    (hq : ∀ᶠ w in 𝓝 w₀, c * (f w * f w) + (w - b) * f w + 1 = 0) :
    2 * c * f w₀ + (w₀ - b) ≠ 0 := fun h ↦ by
  have hf0 : f w₀ = 0 := by linear_combination hf.mul_eq_neg_of_quadratic_eq_zero hq - f' * h
  have hq0 := hq.self_of_nhds
  rw [hf0] at hq0
  simp at hq0

/-- If `f` solves the quadratic `c f(w)² + (w - b) f(w) + 1 = 0` near `w₀` and has derivative
`f'` at `w₀`, then `f' = -f(w₀) / (2 c f(w₀) + (w₀ - b))`. The denominator does not vanish,
by `HasDerivAt.two_mul_mul_add_sub_ne_zero_of_quadratic_eq_zero`. -/
theorem HasDerivAt.eq_neg_div_of_quadratic_eq_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f : 𝕜 → 𝕜} {f' b c w₀ : 𝕜} (hf : HasDerivAt f f' w₀)
    (hq : ∀ᶠ w in 𝓝 w₀, c * (f w * f w) + (w - b) * f w + 1 = 0) :
    f' = -f w₀ / (2 * c * f w₀ + (w₀ - b)) := by
  rw [eq_div_iff (hf.two_mul_mul_add_sub_ne_zero_of_quadratic_eq_zero hq)]
  linear_combination hf.mul_eq_neg_of_quadratic_eq_zero hq
