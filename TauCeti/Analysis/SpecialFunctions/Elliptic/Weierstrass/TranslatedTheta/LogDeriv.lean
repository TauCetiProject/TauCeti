/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.LogDeriv
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Logarithmic derivatives of reduced sigma and translated theta

For any period pair `L : PeriodPair` and non-period translate `t ∉ L.lattice`:
* `PeriodPair.logDeriv_reducedSigma`: `σ_red' / σ_red = ζ - L.sigmaCorrection * z` off `Λ`.
* `PeriodPair.hasDerivAt_logDeriv_reducedSigma`: `(σ_red' / σ_red)' = -℘ - L.sigmaCorrection`.
* `PeriodPair.hasDerivAt_logDeriv_translatedTheta`: `(θ' / θ)' = -℘(· + t) - L.sigmaCorrection`.
* `PeriodPair.deriv_logDeriv_translatedTheta_sub`:
  `(θ' / θ)'(0) - (θ' / θ)'(z) = ℘(z + t) - ℘(t)`.

## Provenance

Adapted and generalized from `New.CMLattice.derivative_derivative_negLogTheta` in
`grh/src/Lib/CM/Integrality/LogTheta.lean` in `grh-lean` (https://github.com/lsernau/grh-lean,
commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `CMLattice d` to
any `PeriodPair` and any `t ∉ L.lattice`.
-/

public section

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair)

/-- Off the lattice, the logarithmic derivative of `L.reducedSigma` is
`L.weierstrassZeta z - L.sigmaCorrection * z`. -/
theorem logDeriv_reducedSigma {z : ℂ} (hz : z ∉ L.lattice) :
    logDeriv L.reducedSigma z = L.weierstrassZeta z - L.sigmaCorrection * z := by
  have he : HasDerivAt (fun w : ℂ ↦ exp (-(L.sigmaCorrection * w ^ 2 / 2)))
      (-(L.sigmaCorrection * z) * exp (-(L.sigmaCorrection * z ^ 2 / 2))) z := by
    have hq : HasDerivAt (fun w : ℂ ↦ -(L.sigmaCorrection * w ^ 2 / 2))
        (-(L.sigmaCorrection * z)) z := by
      have h0 := ((((hasDerivAt_id' z).pow 2).const_mul L.sigmaCorrection).div_const 2).neg
      convert h0 using 1
      ring
    simpa [mul_comm] using hq.cexp
  rw [L.reducedSigma_eq_mul,
    logDeriv_mul (f := fun w : ℂ ↦ exp (-(L.sigmaCorrection * w ^ 2 / 2))) z (exp_ne_zero _)
      (L.weierstrassSigma_ne_zero hz) he.differentiableAt (L.differentiable_weierstrassSigma z),
    logDeriv_apply, he.deriv, mul_div_cancel_right₀ _ (exp_ne_zero _),
    L.logDeriv_weierstrassSigma hz]
  ring

/-- Off the lattice, the second logarithmic derivative of `L.reducedSigma` is
`-℘[L] z - L.sigmaCorrection`. -/
theorem hasDerivAt_logDeriv_reducedSigma {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (logDeriv L.reducedSigma) (-℘[L] z - L.sigmaCorrection) z := by
  have h1 : HasDerivAt (fun w ↦ L.weierstrassZeta w - L.sigmaCorrection * w)
      (-℘[L] z - L.sigmaCorrection) z := by
    simpa only [mul_one] using
      (L.hasDerivAt_weierstrassZeta hz).fun_sub ((hasDerivAt_id' z).const_mul L.sigmaCorrection)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw using
    L.logDeriv_reducedSigma hw

/-- For `t ∉ Λ` and `z + t ∉ Λ`, the second logarithmic derivative of `L.translatedTheta t` is
`-℘[L] (z + t) - L.sigmaCorrection`. -/
theorem hasDerivAt_logDeriv_translatedTheta {t z : ℂ} (ht : t ∉ L.lattice)
    (hzt : z + t ∉ L.lattice) :
    HasDerivAt (logDeriv (L.translatedTheta t)) (-℘[L] (z + t) - L.sigmaCorrection) z := by
  let c : ℂ := -(↑π / ↑(ZLattice.covolume L.lattice) * conj t)
  have hlog : ∀ w : ℂ, w + t ∉ L.lattice →
      logDeriv (L.translatedTheta t) w = c + logDeriv L.reducedSigma (w + t) := fun w hwt ↦ by
    have hfun : L.translatedTheta t =
        (fun x ↦ exp (c * x)) * (fun x ↦ (L.reducedSigma t)⁻¹ * L.reducedSigma (x + t)) := by
      ext x
      simp only [L.translatedTheta_def, ZLattice.form_sigmaSignData_apply, Pi.mul_apply, c,
        div_eq_inv_mul]
      ring_nf
    have hne : (L.reducedSigma t)⁻¹ * L.reducedSigma (w + t) ≠ 0 :=
      mul_ne_zero (inv_ne_zero (mt L.reducedSigma_eq_zero_iff.mp ht))
        (mt L.reducedSigma_eq_zero_iff.mp hwt)
    have hde : HasDerivAt (fun x ↦ exp (c * x)) (c * exp (c * w)) w := by
      simpa [mul_comm] using ((hasDerivAt_id' w).const_mul c).cexp
    rw [hfun, logDeriv_mul (f := fun x ↦ exp (c * x)) w (exp_ne_zero _) hne hde.differentiableAt
      (by fun_prop), logDeriv_apply, hde.deriv, mul_div_cancel_right₀ _ (exp_ne_zero _),
      logDeriv_const_mul _ _ (inv_ne_zero (mt L.reducedSigma_eq_zero_iff.mp ht)),
      logDeriv_apply, deriv_comp_add_const, ← logDeriv_apply]
  have hd : HasDerivAt (fun w ↦ c + logDeriv L.reducedSigma (w + t))
      (-℘[L] (z + t) - L.sigmaCorrection) z := by
    simpa only [zero_add] using
      ((L.hasDerivAt_logDeriv_reducedSigma hzt).comp_add_const z t).const_add c
  refine hd.congr_of_eventuallyEq ?_
  have hopen : IsOpen {w : ℂ | w + t ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
  filter_upwards [hopen.mem_nhds hzt] with w hw using hlog w hw

/-- For `t ∉ Λ` and `z + t ∉ Λ`, `(θ' / θ)'(0) - (θ' / θ)'(z) = ℘(z + t) - ℘(t)`. -/
theorem deriv_logDeriv_translatedTheta_sub {t z : ℂ} (ht : t ∉ L.lattice)
    (hzt : z + t ∉ L.lattice) :
    deriv (logDeriv (L.translatedTheta t)) 0 - deriv (logDeriv (L.translatedTheta t)) z =
      ℘[L] (z + t) - ℘[L] t := by
  rw [(L.hasDerivAt_logDeriv_translatedTheta ht (by simpa using ht)).deriv,
    (L.hasDerivAt_logDeriv_translatedTheta ht hzt).deriv, zero_add]
  ring

end PeriodPair
