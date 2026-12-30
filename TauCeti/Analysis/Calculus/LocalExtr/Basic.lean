/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Fermat's rule on real topological vector spaces

If a real-valued function has a Fréchet derivative at a local minimum or maximum, that
derivative is zero (`IsLocalExtr.hasFDerivAt_eq_zero'`). The corresponding statement for
`fderiv` (`IsLocalExtr.fderiv_eq_zero'`) also holds at points where the function is not
differentiable, since `fderiv` is then zero by definition.

Applied to the difference of a function and an affine function supporting it from below at `x`,
the rule along a line says that every directional derivative at `x` is the slope of the supporting
function (`HasLineDerivAt.eq_apply_of_eventually_add_le`).
-/

public section

open Filter
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E}

/-- **Fermat's rule.** If `g` has Fréchet derivative `g'` at a local extremum, then `g' = 0`.
This extends Mathlib's `IsLocalExtr.hasFDerivAt_eq_zero` to domains without a norm.
See also Mathlib's `HasFDerivAt.lim` and `IsLocalExtr.hasLineDerivAt_eq_zero`. -/
theorem IsLocalExtr.hasFDerivAt_eq_zero' (h : IsLocalExtr g x) (hg : HasFDerivAt g g' x) :
    g' = 0 := by
  -- The restriction to each line has derivative g' v and inherits the extremum at zero.
  ext v
  exact h.hasLineDerivAt_eq_zero (hg.hasLineDerivAt' v)

/-- At a local extremum of a real-valued function on a real topological vector space,
`fderiv` is zero, including when the function is not differentiable there. -/
theorem IsLocalExtr.fderiv_eq_zero' (h : IsLocalExtr g x) : fderiv ℝ g x = 0 := by
  by_cases hg : DifferentiableAt ℝ g x
  · exact h.hasFDerivAt_eq_zero' hg.hasFDerivAt
  · exact fderiv_zero_of_not_differentiableAt hg

/-- **Slope of a supporting affine function.** If the affine function `y ↦ g x + u (y - x)` lies
below `g` near `x`, then every directional derivative of `g` at `x` is the value of `u` in that
direction. The linear functional `u` need not be continuous. -/
theorem HasLineDerivAt.eq_apply_of_eventually_add_le {d : ℝ} {v : E} {u : E →ₗ[ℝ] ℝ}
    (hd : HasLineDerivAt ℝ g d x v) (hu : ∀ᶠ y in 𝓝 x, g x + u (y - x) ≤ g y) : d = u v := by
  have hmin : IsLocalMin (fun y ↦ g y - u y) x := by
    filter_upwards [hu] with y hy
    rw [map_sub] at hy
    linarith
  have hline : HasLineDerivAt ℝ u (u v) x v := by
    simpa [HasLineDerivAt] using (hasDerivAt_mul_const (u v)).const_add (u x)
  have hsub : HasLineDerivAt ℝ (fun y ↦ g y - u y) (d - u v) x v := by
    -- `HasLineDerivAt` is by definition the derivative at `0` of the restriction to the line.
    unfold HasLineDerivAt at hd hline ⊢
    exact hd.fun_sub hline
  exact sub_eq_zero.1 (hmin.hasLineDerivAt_eq_zero hsub)
