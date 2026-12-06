/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedCoordinates
public import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv

/-!
# Logarithmic derivatives of translated theta

For any period pair `L : PeriodPair`, non-period translate `t ∉ L.lattice`, and point `z` with
`z + t ∉ L.lattice`:
* `PeriodPair.logDeriv_translatedTheta`:
  `θ' / θ (z) = σ_red' / σ_red (z + t) - π conj(t) / area(ℂ/Λ)`.
* `PeriodPair.hasDerivAt_logDeriv_translatedTheta`: `(θ' / θ)'(z) = -℘(z + t) - L.sigmaCorrection`.
* `PeriodPair.deriv_logDeriv_translatedTheta_sub_deriv_logDeriv_translatedTheta`: for a second
  point `w` with `w + t ∉ L.lattice`, `(θ' / θ)'(w) - (θ' / θ)'(z) = ℘(z + t) - ℘(w + t)`;
  subtracting the two second logarithmic derivatives cancels `L.sigmaCorrection`.
* `PeriodPair.logDeriv_translatedTheta_zero_of_two_mul_mem`,
  `PeriodPair.deriv_translatedTheta_zero_of_two_mul_mem`: at a half-period `2 * t ∈ L.lattice`
  (`t ∉ L.lattice`), `(θ' / θ)(0) = 0` and `θ'(0) = 0`.
* `PeriodPair.derivative_taylorSeries_logDeriv_translatedTheta`: the Taylor series of `θ' / θ` at
  `0` satisfies `(θ' / θ)' = C (-℘(t) - s₂) - taylorSeries (L.translatedX t) 0`.

## Provenance

Adapted and generalized from `New.CMLattice.derivative_derivative_negLogTheta` in
`grh/src/Lib/CM/Integrality/LogTheta.lean` in `grh-lean` (https://github.com/lsernau/grh-lean,
commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `CMLattice d` to
any `PeriodPair`, any `t ∉ L.lattice`, and any pair of evaluation points.
-/

public section

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair)

/-- For `t ∉ Λ` and `z + t ∉ Λ`, the logarithmic derivative of `L.translatedTheta t` at `z` is
that of `L.reducedSigma` at `z + t`, shifted by the constant `-π conj(t) / area(ℂ/Λ)` coming
from the exponential factor. -/
theorem logDeriv_translatedTheta {t z : ℂ} (ht : t ∉ L.lattice) (hzt : z + t ∉ L.lattice) :
    logDeriv (L.translatedTheta t) z =
      logDeriv L.reducedSigma (z + t) - ↑π / ↑(ZLattice.covolume L.lattice) * conj t := by
  set c : ℂ := -(↑π / ↑(ZLattice.covolume L.lattice) * conj t)
  have hfun : L.translatedTheta t =
      fun x ↦ exp (c * x) * ((L.reducedSigma t)⁻¹ * L.reducedSigma (x + t)) := by
    ext x
    simp only [L.translatedTheta_def, ZLattice.form_sigmaSignData_apply, c, div_eq_inv_mul]
    ring_nf
  have hσt : (L.reducedSigma t)⁻¹ ≠ 0 := inv_ne_zero (mt L.reducedSigma_eq_zero_iff.mp ht)
  rw [hfun, TauCeti.logDeriv_cexp_mul (L := fun x ↦ c * x)
      (g := fun x ↦ (L.reducedSigma t)⁻¹ * L.reducedSigma (x + t))
      (mul_ne_zero hσt (mt L.reducedSigma_eq_zero_iff.mp hzt)) (by fun_prop) (by fun_prop),
    deriv_const_mul_id, logDeriv_const_mul _ _ hσt, logDeriv_apply, deriv_comp_add_const,
    ← logDeriv_apply]
  ring

/-- For `t ∉ Λ` and `z + t ∉ Λ`, the second logarithmic derivative of `L.translatedTheta t` is
`-℘[L] (z + t) - L.sigmaCorrection`. -/
theorem hasDerivAt_logDeriv_translatedTheta {t z : ℂ} (ht : t ∉ L.lattice)
    (hzt : z + t ∉ L.lattice) :
    HasDerivAt (logDeriv (L.translatedTheta t)) (-℘[L] (z + t) - L.sigmaCorrection) z := by
  have hd : HasDerivAt
      (fun w ↦ logDeriv L.reducedSigma (w + t) - ↑π / ↑(ZLattice.covolume L.lattice) * conj t)
      (-℘[L] (z + t) - L.sigmaCorrection) z := by
    simpa only [zero_add] using
      ((L.hasDerivAt_logDeriv_reducedSigma hzt).comp_add_const z t).sub_const _
  refine hd.congr_of_eventuallyEq ?_
  have hopen : IsOpen {w : ℂ | w + t ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
  filter_upwards [hopen.mem_nhds hzt] with w hw using L.logDeriv_translatedTheta ht hw

/-- For `t ∉ Λ`, `w + t ∉ Λ` and `z + t ∉ Λ`,
`(θ' / θ)'(w) - (θ' / θ)'(z) = ℘(z + t) - ℘(w + t)`: the constant `L.sigmaCorrection` cancels. -/
theorem deriv_logDeriv_translatedTheta_sub_deriv_logDeriv_translatedTheta {t w z : ℂ}
    (ht : t ∉ L.lattice) (hwt : w + t ∉ L.lattice) (hzt : z + t ∉ L.lattice) :
    deriv (logDeriv (L.translatedTheta t)) w - deriv (logDeriv (L.translatedTheta t)) z =
      ℘[L] (z + t) - ℘[L] (w + t) := by
  rw [(L.hasDerivAt_logDeriv_translatedTheta ht hwt).deriv,
    (L.hasDerivAt_logDeriv_translatedTheta ht hzt).deriv]
  ring

/-- For `t ∉ Λ`, `(θ' / θ)(0) = ζ(t) - s₂ t - π conj(t) / area(ℂ/Λ)`. -/
theorem logDeriv_translatedTheta_zero {t : ℂ} (ht : t ∉ L.lattice) :
    logDeriv (L.translatedTheta t) 0 =
      L.weierstrassZeta t - L.sigmaCorrection * t -
        ↑π / ↑(ZLattice.covolume L.lattice) * conj t := by
  rw [L.logDeriv_translatedTheta ht (by simpa using ht), zero_add, L.logDeriv_reducedSigma ht]

/-- At a half-period `2 * t ∈ Λ` (`t ∉ Λ`), `(θ' / θ)(0) = 0`. -/
theorem logDeriv_translatedTheta_zero_of_two_mul_mem {t : ℂ} (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) : logDeriv (L.translatedTheta t) 0 = 0 := by
  have hζ : 2 * L.weierstrassZeta t = L.quasiPeriod ⟨2 * t, h2t⟩ := by
    have h1 := L.weierstrassZeta_add_coe (-t) ⟨2 * t, h2t⟩
    have hneg : -t + (2 * t : ℂ) = t := by ring
    rw [hneg, L.weierstrassZeta_neg] at h1
    linear_combination h1
  have hleg := L.quasiPeriod_sub_sigmaCorrection_mul ⟨2 * t, h2t⟩
  rw [L.logDeriv_translatedTheta_zero ht]
  simp only [map_mul, map_ofNat, Complex.ofReal_div] at hleg
  linear_combination (hζ + hleg) / 2

/-- At a half-period `2 * t ∈ Λ` (`t ∉ Λ`), `deriv (L.translatedTheta t) 0 = 0`. -/
theorem deriv_translatedTheta_zero_of_two_mul_mem {t : ℂ} (ht : t ∉ L.lattice)
    (h2t : 2 * t ∈ L.lattice) : deriv (L.translatedTheta t) 0 = 0 := by
  have h := L.logDeriv_translatedTheta_zero_of_two_mul_mem ht h2t
  rwa [logDeriv_apply, L.translatedTheta_zero ht, div_one] at h

/-- For `t ∉ Λ`, the second logarithmic derivative of `L.translatedTheta t` at `0` is
`-℘[L] t - L.sigmaCorrection`. -/
theorem deriv_logDeriv_translatedTheta_zero {t : ℂ} (ht : t ∉ L.lattice) :
    deriv (logDeriv (L.translatedTheta t)) 0 = -℘[L] t - L.sigmaCorrection := by
  simpa only [zero_add] using
    (L.hasDerivAt_logDeriv_translatedTheta (z := 0) ht (by simpa using ht)).deriv

/-- For `t ∉ Λ` and `z + t ∉ Λ`,
`(θ' / θ)'(0) - (θ' / θ)'(z) = L.translatedX t z`. -/
theorem deriv_logDeriv_translatedTheta_zero_sub {t z : ℂ} (ht : t ∉ L.lattice)
    (hzt : z + t ∉ L.lattice) :
    deriv (logDeriv (L.translatedTheta t)) 0 - deriv (logDeriv (L.translatedTheta t)) z =
      L.translatedX t z := by
  simpa only [zero_add, translatedX_apply] using
    L.deriv_logDeriv_translatedTheta_sub_deriv_logDeriv_translatedTheta (w := 0) ht
      (by simpa using ht) hzt

/-- For `t ∉ Λ`, the Taylor series at `0` of `logDeriv (L.translatedTheta t)` satisfies the formal
differential equation
`(logDeriv θ)' = C (-℘(t) - s₂) - taylorSeries (L.translatedX t) 0`. -/
theorem derivative_taylorSeries_logDeriv_translatedTheta {t : ℂ} (ht : t ∉ L.lattice) :
    PowerSeries.derivative (TauCeti.taylorSeries (logDeriv (L.translatedTheta t)) 0) =
      PowerSeries.C (-℘[L] t - L.sigmaCorrection) -
        TauCeti.taylorSeries (L.translatedX t) 0 := by
  have hθ_an : AnalyticAt ℂ (L.translatedTheta t) 0 :=
    (L.differentiable_translatedTheta t).analyticAt 0
  have hθ0 : L.translatedTheta t 0 ≠ 0 := by rw [L.translatedTheta_zero ht]; exact one_ne_zero
  have hld_an : AnalyticAt ℂ (logDeriv (L.translatedTheta t)) 0 := by
    simpa only [logDeriv] using hθ_an.deriv.div hθ_an hθ0
  have hx_an : AnalyticAt ℂ (L.translatedX t) 0 := by
    have hfun : L.translatedX t = (fun w ↦ ℘[L] (w + t)) - fun _ ↦ ℘[L] t :=
      funext fun w ↦ L.translatedX_apply t w
    rw [hfun]
    have hadd : AnalyticAt ℂ (fun w ↦ w + t) 0 := analyticAt_id.add analyticAt_const
    exact (AnalyticAt.comp (f := fun w ↦ w + t)
      (L.analyticOnNhd_weierstrassP (0 + t) (by simpa using ht)) hadd).sub analyticAt_const
  have hopen : IsOpen {w : ℂ | w + t ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add continuous_const)
  have hev : deriv (logDeriv (L.translatedTheta t)) =ᶠ[𝓝 0]
      (fun _ ↦ -℘[L] t - L.sigmaCorrection) - L.translatedX t := by
    filter_upwards [hopen.mem_nhds (by simpa using ht)] with w hw
    simp only [Pi.sub_apply, (L.hasDerivAt_logDeriv_translatedTheta ht hw).deriv, translatedX_apply]
    ring
  rw [TauCeti.derivative_taylorSeries hld_an, TauCeti.taylorSeries_congr hev,
    TauCeti.taylorSeries_sub analyticAt_const hx_an, TauCeti.taylorSeries_const]

/-- For `t ∉ Λ`, the coefficient of `X` in `taylorSeries (logDeriv (L.translatedTheta t)) 0` is
`-℘[L] t - L.sigmaCorrection`. -/
theorem coeff_one_taylorSeries_logDeriv_translatedTheta {t : ℂ} (ht : t ∉ L.lattice) :
    PowerSeries.coeff 1 (TauCeti.taylorSeries (logDeriv (L.translatedTheta t)) 0) =
      -℘[L] t - L.sigmaCorrection := by
  have h := congrArg (PowerSeries.coeff 0) (L.derivative_taylorSeries_logDeriv_translatedTheta ht)
  simp only [PowerSeries.coeff_derivative, zero_add, Nat.cast_zero, mul_one, map_sub,
    PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_eq_constantCoeff,
    TauCeti.constantCoeff_taylorSeries, translatedX_apply, sub_self, sub_zero] at h
  exact h

end PeriodPair
