/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Continuation of solutions of the associated Legendre equation

The associated Legendre equation (DLMF 14.2.2, 14.21.1) of degree `ν` and order `μ` is
`(1 - z²) w'' - 2 z w' + (ν (ν + 1) - μ² / (1 - z²)) w = 0`, written out with `deriv` and
`deriv^[2]`; the equation is not packaged as a predicate. Its left side is holomorphic wherever `w`
is and `1 - z²` does not vanish, so by the identity theorem a holomorphic function that solves the
equation near one point of a preconnected set avoiding `±1` solves it on the whole set. This is how
the equation, proved near one point from a series expansion, is carried to the whole domain of a
Legendre function.

## Main results

* `AnalyticOnNhd.legendreEquation_of_preconnected_of_eventually`: on a preconnected set avoiding
  `±1`, a holomorphic function that solves the associated Legendre equation near one point solves
  it everywhere.

## References

* [DLMF] *NIST Digital Library of Mathematical Functions*, §14.2 and §14.21,
  <https://dlmf.nist.gov/14.2>.
-/

public section

open scoped Topology

namespace AnalyticOnNhd

/-- **Continuation of solutions of the associated Legendre equation.** Let `f` be holomorphic on a
neighbourhood of each point of a preconnected set `V` on which `1 - z²` does not vanish. If `f`
solves the associated Legendre equation with degree `ν` and order `μ` at every point near one point
`z₀ ∈ V`, then it solves it at every point of `V`. -/
theorem legendreEquation_of_preconnected_of_eventually {f : ℂ → ℂ} {V : Set ℂ} {ν μ : ℂ}
    (hf : AnalyticOnNhd ℂ f V) (hVc : IsPreconnected V) (hV₁ : ∀ z ∈ V, 1 - z ^ 2 ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V)
    (hfe : ∀ᶠ z in 𝓝 z₀, (1 - z ^ 2) * deriv^[2] f z - 2 * z * deriv f z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * f z = 0)
    {z : ℂ} (hz : z ∈ V) :
    (1 - z ^ 2) * deriv^[2] f z - 2 * z * deriv f z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * f z = 0 := by
  -- The left side of the equation is holomorphic on `V`, so the identity theorem applies.
  have hR : AnalyticOnNhd ℂ (fun z ↦ (1 - z ^ 2) * deriv (deriv f) z - 2 * z * deriv f z +
      (ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) * f z) V := by
    intro x hx
    have hq : AnalyticAt ℂ (fun z ↦ ν * (ν + 1) - μ ^ 2 / (1 - z ^ 2)) x := by
      fun_prop (disch := exact hV₁ x hx)
    exact (((by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ 1 - z ^ 2) x).mul
      (hf.deriv.deriv x hx)).sub ((by fun_prop : AnalyticAt ℂ (fun z : ℂ ↦ 2 * z) x).mul
        (hf.deriv x hx))).add (hq.mul (hf x hx))
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id] at hfe ⊢
  exact hR.eqOn_zero_of_preconnected_of_eventuallyEq_zero hVc hz₀ hfe hz

end AnalyticOnNhd
