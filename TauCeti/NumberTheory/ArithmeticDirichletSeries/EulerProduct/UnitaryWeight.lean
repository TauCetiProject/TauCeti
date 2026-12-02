/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.BoundedCoefficients
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Weight

/-!
# Euler products of unitary ideal weights

Regrouping the ideal series by the absolute norm preserves its prime Euler product. This
identifies the ordinary Dirichlet series used for analytic continuation with the product whose
prime coefficients occur in prime-density estimates.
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

end TauCeti.UnitaryIdealWeight
