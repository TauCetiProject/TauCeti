/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Optimization.NonlinearProgramming.LinearizedCone
import TauCeti.Analysis.Calculus.LocalExtr.QuadraticGrowth

/-!
# Quadratic growth on the feasible set of a nonlinear program

For a nonlinear program with objective `f`, inequality constraints `g i ≤ 0` and equality
constraints `h j = 0` in a proper real normed space, this file states the second-order sufficient
condition on the critical cone `criticalCone f g h x`. Let `L` be `C²` at `x`, stationary at `x`,
and with increments at most those of `f` on the feasible set, `L y - L x ≤ f y - f x`. If the
Hessian of `L` at `x` is positive on the nonzero critical directions, then `f` grows at least
quadratically on the feasible set near `x`; in particular `x` is a strict local minimizer of `f`
on the feasible set. No constraint qualification is needed.

The intended `L` is the Lagrangian `f + ∑ i, μ i • g i + ∑ j, ν j • h j` of a Karush–Kuhn–Tucker
multiplier `(μ, ν)`, which is at most `f` on the feasible set, agrees with `f` at `x` by
complementary slackness, and is stationary at `x`. The statement follows from the condition on
the tangent cone of the feasible set (`TauCeti.exists_quadratic_growth_of_fderiv_fderiv_pos`),
since tangent directions lie in the linearized cone
(`TauCeti.NonlinearProgramming.posTangentConeAt_feasibleSet_subset_linearizedCone`).

## Main statements

* `TauCeti.NonlinearProgramming.exists_quadratic_growth_of_fderiv_fderiv_pos_on_criticalCone`:
  positivity of the Hessian of `L` on the nonzero critical directions gives quadratic growth of
  `f` on the feasible set.

## References

* F. Pacaud, *Sensitivity analysis for parametric nonlinear programming: a tutorial*,
  arXiv:2504.15851, Definition 2.1, Definition 2.11 and Proposition 2.12.
-/

public section

open Filter
open scoped Topology

namespace TauCeti.NonlinearProgramming

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {f L : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {x : E}

/-- **Second-order sufficient condition on the critical cone.** In a proper real normed space, let
`L` be `C²` at `x`, stationary at `x`, and with increments at most those of `f` on the feasible
set near `x`. If the Hessian of `L` at `x` is positive on every nonzero direction of the critical
cone, then there is `σ > 0` with `f x + σ * ‖y - x‖ ^ 2 ≤ f y` for all feasible `y` near `x`. -/
theorem exists_quadratic_growth_of_fderiv_fderiv_pos_on_criticalCone
    (hL : ContDiffAt ℝ 2 L x) (hLx : fderiv ℝ L x = 0)
    (hLf : ∀ᶠ y in 𝓝[feasibleSet g h] x, L y - L x ≤ f y - f x)
    (hpos : ∀ d ∈ criticalCone f g h x, d ≠ 0 → 0 < fderiv ℝ (fderiv ℝ L) x d d) :
    ∃ σ > 0, ∀ᶠ y in 𝓝[feasibleSet g h] x, f x + σ * ‖y - x‖ ^ 2 ≤ f y :=
  exists_quadratic_growth_of_fderiv_fderiv_pos hL hLx hLf fun d hd hd0 hfd ↦
    hpos d (mem_criticalCone_of_mem_posTangentConeAt hd hfd) hd0

end TauCeti.NonlinearProgramming
