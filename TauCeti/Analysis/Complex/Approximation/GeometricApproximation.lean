/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import TauCeti.Analysis.Complex.Approximation.BernsteinConverse
import TauCeti.Analysis.Complex.Approximation.Chebyshev.Projection

/-!
# Geometric polynomial approximation characterizes analyticity on `[-1, 1]`

A function `f : ℝ → ℂ` has polynomial approximations `q n` of degree at most `n` with
`‖f x - q n x‖ ≤ C ρ⁻ⁿ` on `[-1, 1]` for some `ρ > 1` exactly when it extends to a function
analytic on an open neighbourhood of `[-1, 1]` in `ℂ` (`TauCeti.exists_geometric_polyApprox_iff`).
The rate of best polynomial approximation thus detects analyticity on the interval.

Geometric approximation gives analyticity on the Bernstein ellipse of parameter `ρ` by Bernstein's
converse (`TauCeti.exists_analyticOnNhd_of_geometric_polyApprox`). Conversely, an open
neighbourhood of `[-1, 1]` contains the closure of a Bernstein ellipse
(`TauCeti.exists_closure_bernsteinEllipse_subset`), on which the extension is bounded, and the
Chebyshev projections, which are polynomials of degree at most `n`, converge geometrically on
`[-1, 1]` (`TauCeti.norm_sub_chebyshevProj_le_of_differentiableOn_bernsteinEllipse`).

## Main results

* `TauCeti.exists_geometric_polyApprox_iff`: geometric polynomial approximation on `[-1, 1]` is
  equivalent to analytic extension to an open neighbourhood of `[-1, 1]`.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, 2013, Theorems 8.2
  and 8.3.
-/

public section

open Polynomial Set

namespace TauCeti

/-- **Analyticity and geometric polynomial approximation** (Trefethen, Theorems 8.2 and 8.3). A
function `f : ℝ → ℂ` has polynomial approximations `q n` of degree at most `n` within `C / ρ ^ n` of
`f` on `[-1, 1]`, for some `ρ > 1` and `C`, if and only if `f` agrees on `[-1, 1]` with a function
analytic on an open set `U ⊆ ℂ` containing `[-1, 1]`. -/
theorem exists_geometric_polyApprox_iff {f : ℝ → ℂ} :
    (∃ ρ > 1, ∃ C : ℝ, ∃ q : ℕ → ℂ[X], (∀ n, (q n).natDegree ≤ n) ∧
        ∀ n, ∀ x ∈ Icc (-1 : ℝ) 1, ‖f x - (q n).eval (x : ℂ)‖ ≤ C / ρ ^ n) ↔
      ∃ U : Set ℂ, IsOpen U ∧ (∀ x ∈ Icc (-1 : ℝ) 1, (x : ℂ) ∈ U) ∧
        ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F U ∧ ∀ x ∈ Icc (-1 : ℝ) 1, F x = f x := by
  constructor
  · rintro ⟨ρ, hρ, C, q, hdeg, happrox⟩
    obtain ⟨F, hF, hFf⟩ := exists_analyticOnNhd_of_geometric_polyApprox hρ.le q hdeg happrox
    exact ⟨bernsteinEllipse ρ, isOpen_bernsteinEllipse ρ,
      fun x hx ↦ ofReal_mem_bernsteinEllipse_of_mem_Icc hρ hx, F, hF, hFf⟩
  · rintro ⟨U, hU, hIcc, F, hF, hFf⟩
    -- `F` is holomorphic on an ellipse whose compact closure lies in `U`, so bounded there.
    obtain ⟨ρ, hρ, hρU⟩ := exists_closure_bernsteinEllipse_subset hU hIcc
    obtain ⟨M, hM⟩ := (isCompact_closure_bernsteinEllipse ρ).exists_bound_of_continuousOn
      (hF.continuousOn.mono hρU)
    -- The Chebyshev projections of `f` are the approximating polynomials.
    choose q hdeg hq using exists_polynomial_chebyshevProj f
    refine ⟨ρ, hρ, 2 * M / (ρ - 1), q, fun n ↦ natDegree_le_of_degree_le (hdeg n),
      fun n x hx ↦ ?_⟩
    have h := norm_sub_chebyshevProj_le_of_differentiableOn_bernsteinEllipse hρ
      (hF.differentiableOn.mono (subset_closure.trans hρU)) (fun z hz ↦ hM z (subset_closure hz))
      n hx
    rw [hFf x hx, chebyshevProj_congr hFf n, hq n, Complex.coe_algebraMap] at h
    simpa only [div_div, mul_comm (ρ - 1)] using h

end TauCeti
