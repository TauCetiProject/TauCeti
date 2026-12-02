/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients

/-!
# Euler products of unitary ideal weights

For a unitary ideal weight, the Dirichlet series regrouped by absolute norm agrees with its
prime Euler product on `Re s > 1`, by `TauCeti.MultiplicativeIdealWeight.hasProd_eulerFactor`.
If the weight has cancellation, the product admits an analytic continuation to
`Re s > 1 - 1 / [K : ℚ]`, in particular at `s = 1`.
-/

public section

open IsDedekindDomain
open scoped NumberField

namespace TauCeti.UnitaryIdealWeight

variable {K : Type*} [Field K] [NumberField K]

/-- For a unitary ideal weight with cancellation, its prime Euler product on `Re s > 1`
admits an analytic continuation to `Re s > 1 - 1 / [K : ℚ]`. -/
theorem exists_analyticOnNhd_eqOn_primeEulerProduct_of_hasCancellation {w : UnitaryIdealWeight K}
    (hw : HasCancellation w) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} ∧
      Set.EqOn F (primeEulerProduct (fun v ↦ w.val v.asIdeal)) {s | 1 < s.re} := by
  refine ⟨continuedLFunctionOfWeight w,
    (differentiableOn_continuedLFunctionOfWeight hw).analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re), fun s hs ↦ ?_⟩
  rw [continuedLFunctionOfWeight_eq_LSeries w hs, w.toIdealArithmeticFunction_eq_val,
    primeEulerProduct_def]
  have hsum := summable_idealTerm_of_unitary_of_one_lt_re w hs
  rw [w.toIdealArithmeticFunction_eq_val] at hsum
  exact (w.val.hasProd_eulerFactor hsum).tprod_eq.symm

end TauCeti.UnitaryIdealWeight
