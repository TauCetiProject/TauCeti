/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Self-concordant functions

`TauCeti.SelfConcordantOn` uses `ContDiffOn` and `ConvexOn` on an open set and compares the
diagonal evaluations of the third and second Fréchet derivatives. This is the function
class used in the analysis of Newton and interior-point methods.
`TauCeti.SelfConcordantOn.abs_fderiv_fderiv_fderiv_le` expresses the same bound in terms
of nested Fréchet derivatives. To convert just the second derivative on the diagonal, use
`iteratedFDeriv_two_apply` with the constant tuple `fun _ ↦ v`; this needs no
self-concordance or domain membership hypothesis.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function is self-concordant on `U` if `U` is open, the function is convex and three times
continuously differentiable on `U`, and the absolute third directional derivative is at most twice
the second directional derivative to the power `3 / 2` at each point of `U` in every direction.
This is the inequality of Boyd–Vandenberghe, *Convex Optimization*, (9.41), applied along lines.
No boundary growth condition is imposed. -/
structure SelfConcordantOn (f : E → ℝ) (U : Set E) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ 3 f U
  convexOn : ConvexOn ℝ U f
  abs_third_le : ∀ x ∈ U, ∀ v : E,
    |iteratedFDeriv ℝ 3 f x (fun _ ↦ v)| ≤
      2 * iteratedFDeriv ℝ 2 f x (fun _ ↦ v) ^ ((3 : ℝ) / 2)

/-- The self-concordance inequality at a point of `U`, expressed using nested Fréchet
derivatives in a single direction. -/
theorem SelfConcordantOn.abs_fderiv_fderiv_fderiv_le {f : E → ℝ} {U : Set E}
    (hf : SelfConcordantOn f U) {x : E} (hx : x ∈ U) (v : E) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v v v| ≤
      2 * fderiv ℝ (fderiv ℝ f) x v v ^ ((3 : ℝ) / 2) := by
  simpa only [iteratedFDeriv_three_apply, iteratedFDeriv_two_apply] using hf.abs_third_le x hx v

end TauCeti
