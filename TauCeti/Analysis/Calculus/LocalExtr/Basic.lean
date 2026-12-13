/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.LocalExtr.LineDeriv
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Fermat's rule on real topological vector spaces

If a real-valued function has a Fréchet derivative at a local minimum or maximum, that
derivative is zero (`IsLocalExtr.hasFDerivAt_eq_zero'`). The corresponding statement for
`fderiv` (`IsLocalExtr.fderiv_eq_zero'`) also holds at points where the function is not
differentiable, since `fderiv` is then zero by definition.
-/

public section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {g : E → ℝ} {g' : E →L[ℝ] ℝ} {x : E}

/-- **Fermat's rule.** If `g` has Fréchet derivative `g'` at a local extremum, then `g' = 0`.
This extends Mathlib's `IsLocalExtr.hasFDerivAt_eq_zero` to domains without a norm.
`HasFDerivAt.hasLineDerivAt'` obtains the directional limit from `HasFDerivAt.lim`, and
`IsLocalExtr.hasLineDerivAt_eq_zero` (the common form of `IsLocalMin.hasLineDerivAt_eq_zero`
and `IsLocalMax.hasLineDerivAt_eq_zero`) makes it vanish in every direction. -/
theorem IsLocalExtr.hasFDerivAt_eq_zero' (h : IsLocalExtr g x) (hg : HasFDerivAt g g' x) :
    g' = 0 := by
  ext v
  exact h.hasLineDerivAt_eq_zero (hg.hasLineDerivAt' v)

/-- At a local extremum of a real-valued function on a real topological vector space,
`fderiv` is zero, including when the function is not differentiable there. -/
theorem IsLocalExtr.fderiv_eq_zero' (h : IsLocalExtr g x) : fderiv ℝ g x = 0 := by
  by_cases hg : DifferentiableAt ℝ g x
  · exact h.hasFDerivAt_eq_zero' hg.hasFDerivAt
  · exact fderiv_zero_of_not_differentiableAt hg
