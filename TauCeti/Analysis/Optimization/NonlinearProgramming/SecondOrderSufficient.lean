/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Optimization.NonlinearProgramming.Lagrangian
import TauCeti.Analysis.Calculus.LocalExtr.QuadraticGrowth

/-!
# Quadratic growth on the feasible set of a nonlinear program

For a nonlinear program with objective `f`, inequality constraints `g i ≤ 0` and equality
constraints `h j = 0` in a proper real normed space, this file states the second-order sufficient
condition on the critical cone `criticalCone f g h x`. Let `L` be `C²` at `x`, stationary at `x`,
and with increments at most those of `f` on the feasible set, `L y - L x ≤ f y - f x`. If the
Hessian of `L` at `x` is positive on the nonzero critical directions, then `f` grows at least
quadratically on the feasible set near `x`; in particular, if `x` is feasible, it is a strict
local minimizer of `f` on the feasible set. No constraint qualification is needed.

The statement follows from the condition on the tangent cone of the feasible set
(`TauCeti.exists_quadratic_growth_of_fderiv_fderiv_pos`), since tangent directions lie in the
linearized cone (`TauCeti.NonlinearProgramming.posTangentConeAt_feasibleSet_subset_linearizedCone`).

The intended `L` is the Lagrangian `TauCeti.NonlinearProgramming.lagrangian f g h μ ν` of a
Karush–Kuhn–Tucker multiplier `(μ, ν)`, which is at most `f` on the feasible set, agrees with `f`
at `x` by complementary slackness, and is stationary at `x`; its Hessian is
`TauCeti.NonlinearProgramming.lagrangianHessian f g h x μ ν`. This gives the second-order
sufficient condition in its usual form: if the objective and the constraints with a nonzero
multiplier are `C²` at `x` and the Hessian of the Lagrangian is positive on the nonzero critical
directions, then `f` grows at least quadratically on the feasible set near `x`.

## Main statements

* `TauCeti.NonlinearProgramming.exists_quadratic_growth_of_fderiv_fderiv_pos_on_criticalCone`:
  positivity of the Hessian of `L` on the nonzero critical directions gives quadratic growth of
  `f` on the feasible set.
* `TauCeti.NonlinearProgramming.exists_quadratic_growth_of_lagrangianHessian_pos`: the
  second-order sufficient condition for a Karush–Kuhn–Tucker multiplier.

## References

* F. Pacaud, *Sensitivity analysis for parametric nonlinear programming: a tutorial*,
  arXiv:2504.15851, Definition 2.1, Definition 2.11 and Proposition 2.12.
* A. Nemirovski, *Optimization II: Numerical Methods for Nonlinear Continuous Optimization*,
  lecture notes, Technion, 1999, Theorem 8.2.7, p. 167 (under LICQ, with positivity on a larger
  subspace).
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

/-- **Second-order sufficient condition.** In a proper real normed space, let `(μ, ν)` be a
Karush–Kuhn–Tucker multiplier at `x`, and let the objective and the constraints with a nonzero
multiplier be `C²` at `x` (for instance `f`, the active inequality constraints and the equality
constraints). If the Hessian of the Lagrangian is positive on every nonzero direction of the
critical cone, then there is `σ > 0` with `f x + σ * ‖y - x‖ ^ 2 ≤ f y` for all feasible `y` near
`x`; in particular, if `x` is feasible, it is a strict local minimizer of `f` on the feasible set.
No constraint qualification is assumed. -/
theorem exists_quadratic_growth_of_lagrangianHessian_pos [Fintype ι] [Fintype κ]
    {μ : ι → ℝ} {ν : κ → ℝ} (hkkt : IsKKTMultiplier f g h x μ ν) (hf : ContDiffAt ℝ 2 f x)
    (hg : ∀ i, μ i ≠ 0 → ContDiffAt ℝ 2 (g i) x) (hh : ∀ j, ν j ≠ 0 → ContDiffAt ℝ 2 (h j) x)
    (hpos : ∀ d ∈ criticalCone f g h x, d ≠ 0 → 0 < lagrangianHessian f g h x μ ν d) :
    ∃ σ > 0, ∀ᶠ y in 𝓝[feasibleSet g h] x, f x + σ * ‖y - x‖ ^ 2 ≤ f y := by
  -- Away from the closure of the feasible set the conclusion is vacuous.
  by_cases hx : x ∈ closure (feasibleSet g h)
  swap
  · rw [mem_closure_iff_nhdsWithin_neBot, not_neBot] at hx
    exact ⟨1, one_pos, by simp [hx]⟩
  -- An equality constraint with a nonzero multiplier is continuous at `x`, so it vanishes there;
  -- with complementary slackness, the Lagrangian agrees with `f` at `x`.
  have hhx (j : κ) : ν j * h j x = 0 := by
    rcases eq_or_ne (ν j) 0 with hj | hj
    · simp [hj]
    have hcl : h j x ∈ closure ({0} : Set ℝ) :=
      (hh j hj).continuousAt.continuousWithinAt.mem_closure hx fun y hy ↦ (mem_feasibleSet.1 hy).2 j
    rw [closure_singleton, Set.mem_singleton_iff] at hcl
    rw [hcl, mul_zero]
  have hLx := lagrangian_eq_of_forall_mul_eq_zero (f := f) hkkt.mul_eq_zero hhx
  refine exists_quadratic_growth_of_fderiv_fderiv_pos_on_criticalCone
    (contDiffAt_lagrangian hf hg hh)
    (hkkt.fderiv_lagrangian_eq_zero (hf.differentiableAt two_ne_zero)
      (fun i hi ↦ (hg i hi).differentiableAt two_ne_zero)
      fun j hj ↦ (hh j hj).differentiableAt two_ne_zero) ?_ fun d hd hd0 ↦ ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    linarith [lagrangian_le_of_mem_feasibleSet (f := f) (ν := ν) hkkt.nonneg hy]
  · rw [fderiv_fderiv_lagrangian_apply hf hg hh]
    exact hpos d hd hd0

end TauCeti.NonlinearProgramming
