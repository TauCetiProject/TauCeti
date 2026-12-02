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

Regrouping the ideal series by the absolute norm preserves its prime Euler product. This
identifies the ordinary Dirichlet series used for analytic continuation with the product whose
prime coefficients occur in prime-density estimates. If the weight has cancellation, the
resulting Euler product has an analytic continuation at `s = 1`.
-/

public section

open IsDedekindDomain
open scoped NumberField

namespace TauCeti.UnitaryIdealWeight

variable {K : Type*} [Field K] [NumberField K]

/-- The norm-regrouped Dirichlet series of a unitary ideal weight equals the Euler product of
its prime values in the half-plane of absolute convergence. Zero values give omitted factors. -/
theorem LSeries_normCoeff_eq_primeEulerProduct (χ : UnitaryIdealWeight K) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (normCoeff K χ.toIdealArithmeticFunction) s =
      primeEulerProduct (fun v ↦ χ.val v.asIdeal) s := by
  apply LSeriesHasSum.LSeries_eq
  apply regroupByNorm
  refine (hasSum_primeEulerProduct χ.val.toMonoidWithZeroHom χ.norm_le_one hs).congr_fun
    (fun I ↦ ?_)
  rw [idealTerm_def, toIdealArithmeticFunction_apply,
    MultiplicativeIdealWeight.coe_toMonoidWithZeroHom]

/-- For a unitary ideal weight with cancellation, its prime Euler product on `Re s > 1`
admits an analytic continuation at `s = 1`. -/
theorem exists_analyticAt_one_eqOn_primeEulerProduct_of_hasCancellation {w : UnitaryIdealWeight K}
    (hw : HasCancellation w) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 1 ∧
      Set.EqOn F (primeEulerProduct (fun v ↦ w.val v.asIdeal)) {s | 1 < s.re} := by
  refine ⟨continuedLFunctionOfWeight w, ?_, fun s hs ↦ ?_⟩
  · exact (differentiableOn_continuedLFunctionOfWeight hw).analyticAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simpa using cancellationExponent_lt_one (K := K)))
  · exact (continuedLFunctionOfWeight_eq_LSeries w hs).trans
      (w.LSeries_normCoeff_eq_primeEulerProduct hs)

end TauCeti.UnitaryIdealWeight
