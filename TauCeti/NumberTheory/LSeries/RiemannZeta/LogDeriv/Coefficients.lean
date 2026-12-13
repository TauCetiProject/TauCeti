/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# Taylor coefficients of the negative regularized zeta logarithmic derivative

The coefficients `η_j` of `−ζ′/ζ(1 + t) − 1/t` enter the arithmetic formula for the
Li coefficients.

## Main results

* `TauCeti.zetaLogDerivCoeff` defines `η_j` by normalized iterated derivatives;
  `TauCeti.iteratedDeriv_logDeriv_riemannZeta₁_one` recovers the derivatives.
* `TauCeti.hasFPowerSeriesAt_neg_logDeriv_riemannZeta₁` gives the expansion at `1`.
* `TauCeti.zetaLogDerivCoeff_zero` evaluates `η₀` as the negative Euler–Mascheroni constant.

## References

* J. C. Lagarias, *Li coefficients for automorphic L-functions*, arXiv:math/0404394v4,
  (4.5) p. 15 and (4.12) p. 16.
-/

public section

namespace TauCeti

/-- Lagarias’s coefficient `η_j`: the `j`th Taylor coefficient of the negative logarithmic
derivative of `riemannZeta₁` at `1` (see Lagarias, (4.12), in References). -/
noncomputable def zetaLogDerivCoeff (j : ℕ) : ℂ :=
  -(iteratedDeriv j (logDeriv riemannZeta₁) 1 / (j.factorial : ℂ))

/-- The coefficient `η_j` is the negative of the `j`th derivative divided by `j!`. -/
theorem zetaLogDerivCoeff_eq_neg_div (j : ℕ) :
    zetaLogDerivCoeff j = -(iteratedDeriv j (logDeriv riemannZeta₁) 1 / (j.factorial : ℂ)) := by
  rw [zetaLogDerivCoeff]

/-- Recover the `j`th derivative of the regularized zeta logarithmic derivative at `1`
by multiplying the coefficient `η_j` by `-j!`. -/
theorem iteratedDeriv_logDeriv_riemannZeta₁_one (j : ℕ) :
    iteratedDeriv j (logDeriv riemannZeta₁) 1 = -(j.factorial : ℂ) * zetaLogDerivCoeff j := by
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  rw [zetaLogDerivCoeff_eq_neg_div, neg_mul_neg, mul_comm, div_mul_cancel₀ _ hj]

/-- The negative logarithmic derivative of `riemannZeta₁` has the power series with coefficients
`zetaLogDerivCoeff` at `1`. -/
theorem hasFPowerSeriesAt_neg_logDeriv_riemannZeta₁ :
    HasFPowerSeriesAt (fun s => -logDeriv riemannZeta₁ s)
      (FormalMultilinearSeries.ofScalars ℂ zetaLogDerivCoeff) 1 := by
  have ha : AnalyticAt ℂ (logDeriv riemannZeta₁) 1 :=
    (differentiable_riemannZeta₁.analyticAt 1).logDeriv (by simp)
  have hc : (fun j => iteratedDeriv j (fun s => -logDeriv riemannZeta₁ s) 1 /
      (j.factorial : ℂ)) = zetaLogDerivCoeff := by
    funext j
    have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    rw [iteratedDeriv_fun_neg, iteratedDeriv_logDeriv_riemannZeta₁_one]
    rw [neg_mul, neg_neg, mul_comm, mul_div_cancel_right₀ _ hj]
  rw [← hc]
  exact ha.neg.hasFPowerSeriesAt

/-- The constant Taylor coefficient of the negative of `logDeriv riemannZeta₁` at `1` is the
negative of `Real.eulerMascheroniConstant`. -/
@[simp] theorem zetaLogDerivCoeff_zero :
    zetaLogDerivCoeff 0 = -(Real.eulerMascheroniConstant : ℂ) := by
  rw [zetaLogDerivCoeff_eq_neg_div, iteratedDeriv_zero,
    ← DirichletCharacter.LFunctionTrivChar₁_one_eq_riemannZeta₁,
    DirichletCharacter.logDeriv_LFunctionTrivChar₁_one_one]
  norm_num [Nat.factorial_zero]

end TauCeti
