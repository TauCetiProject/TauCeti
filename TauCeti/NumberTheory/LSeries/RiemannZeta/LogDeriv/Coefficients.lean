/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# Taylor coefficients of the negative regularized zeta logarithmic derivative

`TauCeti.zetaLogDerivCoeff` gives the Taylor coefficients of the negative of
`logDeriv riemannZeta₁` at `1`. `TauCeti.zetaLogDerivCoeff_zero` evaluates the constant term using
`DirichletCharacter.logDeriv_LFunctionTrivChar₁_one_one`.
-/

public section

namespace TauCeti

/-- Lagarias’s coefficient `η_j`: the `j`th Taylor coefficient of the negative logarithmic
derivative of `riemannZeta₁` at `1` (Lagarias, (4.12)). -/
noncomputable def zetaLogDerivCoeff (j : ℕ) : ℂ :=
  -(1 / (j.factorial : ℂ)) * iteratedDeriv j (logDeriv riemannZeta₁) 1

/-- The defining formula for the Taylor coefficients of the negative logarithmic derivative. -/
@[simp] theorem zetaLogDerivCoeff_def (j : ℕ) :
    zetaLogDerivCoeff j = -(1 / (j.factorial : ℂ)) * iteratedDeriv j (logDeriv riemannZeta₁) 1 := by
  rw [zetaLogDerivCoeff]

/-- The constant Taylor coefficient of the negative of `logDeriv riemannZeta₁` at `1` is the
negative of `Real.eulerMascheroniConstant`. -/
theorem zetaLogDerivCoeff_zero : zetaLogDerivCoeff 0 = -(Real.eulerMascheroniConstant : ℂ) := by
  rw [zetaLogDerivCoeff_def, iteratedDeriv_zero, logDeriv_riemannZeta₁_one]
  norm_num [Nat.factorial_zero]

end TauCeti
