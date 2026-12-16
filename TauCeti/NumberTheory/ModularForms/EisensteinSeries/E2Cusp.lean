/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform

/-!
# The width-one cusp function of E₂ and its values on logarithmic cusp charts.
-/

public noncomputable section
open scoped BigOperators
open UpperHalfPlane Derivative EisensteinSeries ModularForm

namespace TauCeti.ModularCovariantDifferentialEquations

/-- The width-one cusp extension of the normalized weight-two Eisenstein series. -/
def e2CuspExtension : ℂ → ℂ :=
  Function.Periodic.cuspFunction 1 (E2 ∘ UpperHalfPlane.ofComplex)

/-- The width-one cusp extension is the native periodic cusp function. -/
theorem e2CuspExtension_def : e2CuspExtension =
    Function.Periodic.cuspFunction 1 (E2 ∘ UpperHalfPlane.ofComplex) := (rfl)

/-- The cusp extension of `E₂` is analytic at the cusp. -/
theorem e2CuspExtension_analyticAt : AnalyticAt ℂ e2CuspExtension 0 := by
  simpa [e2CuspExtension_def, UpperHalfPlane.cuspFunction] using
    (_root_.UpperHalfPlane.analyticAt_cuspFunction_zero (f := E2) one_pos
      E2_periodic E2_mdifferentiable isBoundedAtImInfty_E2)

/-- The value of the cusp extension of `E₂` at the cusp is its constant term, one. -/
@[simp]
theorem e2CuspExtension_zero : e2CuspExtension 0 = 1 := by
  have hvalue : UpperHalfPlane.valueAtInfty E2 = 1 :=
    tendsto_E2_atImInfty.limUnder_eq
  calc
    e2CuspExtension 0 = UpperHalfPlane.valueAtInfty E2 := by
      simpa [e2CuspExtension_def, UpperHalfPlane.cuspFunction] using
        (_root_.UpperHalfPlane.cuspFunction_apply_zero (f := E2) one_pos
          e2CuspExtension_analyticAt E2_periodic)
    _ = 1 := hvalue

/-- On a principal-log cusp chart, the cusp extension of `E₂` agrees with the
upper-half-plane Eisenstein series. -/
theorem e2CuspExtension_eqOn_of_eqOn_log {U : Set ℂ}
    {τ : ℂ → ℍ}
    (hτ : Set.EqOn (fun z => (τ z : ℂ))
      (fun z => Complex.log z / (2 * Real.pi * Complex.I)) U) :
    Set.EqOn e2CuspExtension (E2 ∘ τ) U := by
  intro q hq
  have hq0 : q ≠ 0 := by
    intro hzero
    have hτzero : (τ q : ℂ) = 0 := by simpa [hzero] using hτ hq
    have hpos : 0 < (τ q : ℂ).im := (τ q).im_pos
    rw [hτzero, Complex.zero_im] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  rw [e2CuspExtension_def, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hq0]
  have hinv : Function.Periodic.invQParam 1 q = (τ q : ℂ) := by
    calc
      Function.Periodic.invQParam 1 q =
          Complex.log q / (2 * Real.pi * Complex.I) := by
        simp [Function.Periodic.invQParam, div_eq_mul_inv]
        ring
      _ = (τ q : ℂ) := (hτ hq).symm
  -- Expose composition and the upper-half-plane coercion before rewriting the chart.
  change E2 (UpperHalfPlane.ofComplex (Function.Periodic.invQParam 1 q)) = E2 (τ q)
  rw [hinv]
  simp

end TauCeti.ModularCovariantDifferentialEquations
