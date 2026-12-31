/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Shifting a graph along its normal direction

Let `f : ℝ → ℝ` have derivative `f'` at `x`. The upward unit normal to its graph at `x` is
`(-f', 1) / √(1 + f' ^ 2)`. Translating the graph by `h` in this direction gives, over the point
`x`, the height `f (x + h * f' / √(1 + f' ^ 2)) + h / √(1 + f' ^ 2)`. Its derivative at `h = 0` is
the arc length density `√(1 + f' ^ 2)`.

## Main results

* `HasDerivAt.normal_shift`: the derivative of the height of the translated graph.
* `TauCeti.exists_unit_hasDerivAt_shift`: at every point `x` some unit vector translates the graph
  so that its height over `x` grows at rate `√(1 + deriv f x ^ 2)`, also where `f` is not
  differentiable.
-/

public section

open Real

/-- If `f` has derivative `f'` at `x`, then the height over `x` of the graph of `f` translated by
`h` along its upward unit normal at `x` has derivative `√(1 + f' ^ 2)` at `h = 0`. -/
theorem HasDerivAt.normal_shift {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun h ↦ f (x + h * (f' / √(1 + f' ^ 2))) + h * (1 / √(1 + f' ^ 2)))
      (√(1 + f' ^ 2)) 0 := by
  have hc2 : √(1 + f' ^ 2) ^ 2 = 1 + f' ^ 2 := sq_sqrt (by positivity)
  have h := (hf.comp_of_eq 0
    (((hasDerivAt_id' (0 : ℝ)).mul_const (f' / √(1 + f' ^ 2))).const_add x) (by simp)).add
    ((hasDerivAt_id' (0 : ℝ)).mul_const (1 / √(1 + f' ^ 2)))
  refine h.congr_deriv ?_
  field_simp
  linarith

namespace TauCeti

/-- For every `f : ℝ → ℝ` and every `x` there is a unit vector `(-a, b)` such that the height over
`x` of the graph of `f` translated by `h • (-a, b)` has derivative `√(1 + deriv f x ^ 2)` at
`h = 0`. Where `f` is differentiable this is the upward unit normal. Elsewhere `deriv f x = 0`
and the vector is vertical. -/
theorem exists_unit_hasDerivAt_shift (f : ℝ → ℝ) (x : ℝ) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      HasDerivAt (fun h ↦ f (x + h * a) + h * b) (√(1 + deriv f x ^ 2)) 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · refine ⟨_, _, ?_, hd.hasDerivAt.normal_shift⟩
    rw [div_pow, div_pow, sq_sqrt (by positivity)]
    field_simp
    ring
  · refine ⟨0, 1, by norm_num, ?_⟩
    simpa [deriv_zero_of_not_differentiableAt hd] using
      (hasDerivAt_id' (0 : ℝ)).const_add (f x)

end TauCeti
