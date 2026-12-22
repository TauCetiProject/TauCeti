/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedTheta.Basic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.TranslatedCoordinates
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.PowerSeries.Log.Basic
import TauCeti.Analysis.Calculus.LogDeriv.TaylorSeries
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.Analysis.Complex.AppellHumbert.Translation.LogDeriv
import TauCeti.Analysis.Calculus.Deriv.Parity
import TauCeti.Analysis.Calculus.LogDeriv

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

At the basepoint `0`:
* `PeriodPair.logDeriv_translatedTheta_zero_of_two_mul_mem`: for any `t` with
  `2 * t ∈ L.lattice`, `(θ' / θ)(0) = 0`, as `θ` is even.
* `PeriodPair.coeff_one_taylorSeries_translatedTheta`: for any `t` with `2 * t ∈ L.lattice`, the
  Taylor series of `θ` at `0` has no linear term, again as `θ` is even.
* `PeriodPair.derivative_taylorSeries_logDeriv_translatedTheta`: for `t ∉ L.lattice`, the Taylor
  series of `θ' / θ` at `0` satisfies
  `(θ' / θ)' = C (-℘(t) - s₂) - taylorSeries (L.translatedX t) 0`.
* `PeriodPair.coeff_one_taylorSeries_logDeriv_translatedTheta`: for `t ∉ L.lattice`, the
  coefficient of `X` in the Taylor series of `θ' / θ` at `0` is `-℘(t) - s₂`.

For the formal negative logarithm `g = -logOf Θ` of the Taylor series `Θ` of `θ` at `0`, which
has constant coefficient one because `θ(0) = 1`:
* `PeriodPair.derivative_derivative_neg_logOf_taylorSeries_translatedTheta`: for `t ∉ L.lattice`,
  `g'' = C (℘(t) + s₂) + taylorSeries (L.translatedX t) 0`, so `g''(0) = ℘(t) + s₂`.
* `PeriodPair.derivative_derivative_neg_logOf_map_taylorSeries_translatedTheta`: the same identity
  with coefficients read through any ring homomorphism from `ℂ` to a `ℚ`-algebra, such as an
  embedding of `ℂ` into `ℂ_p`.

## Provenance

Adapted and generalized from `New.CMLattice.derivative_derivative_negLogTheta` and
`New.CMLattice.coeff_two_negLogTheta` in `grh/src/Lib/CM/Integrality/LogTheta.lean` in
`grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), generalized from `CMLattice d` to any `PeriodPair`, any `t ∉ L.lattice`, and any
pair of evaluation points; the basepoint and Taylor-series statements at `0` likewise hold for
every `PeriodPair`, and the half-period vanishing for every `t` with `2 * t ∈ L.lattice`.
The formal-logarithm statements are adapted from TauCetiProject/TauCeti#50982 by sqrt-of-2.
-/

public section

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace PeriodPair

variable (L : PeriodPair)

private theorem logDeriv_translatedTheta_eq_logDeriv_twistedTranslate {t : ℂ}
    (ht : t ∉ L.lattice) :
    logDeriv (L.translatedTheta t) =
      logDeriv ((ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma) := by
  let D := ZLattice.sigmaSignData L.lattice
  let F := D.twistedTranslate t L.reducedSigma
  have h₀ : F 0 ≠ 0 := by
    simpa only [F, ne_eq, D.twistedTranslate_apply_eq_zero_iff, zero_add,
      L.reducedSigma_eq_zero_iff] using ht
  have heq : F = fun w ↦ F 0 * L.translatedTheta t w := by
    funext w
    simpa only [Pi.smul_apply, smul_eq_mul] using
      congrFun (L.twistedTranslate_reducedSigma_eq_smul_translatedTheta ht) w
  funext z
  calc
    logDeriv (L.translatedTheta t) z = logDeriv (fun w ↦ F 0 * L.translatedTheta t w) z :=
      (logDeriv_const_mul z (F 0) h₀).symm
    _ = logDeriv F z := by rw [← heq]

/-- For `t ∉ Λ` and `z + t ∉ Λ`, the logarithmic derivative of `L.translatedTheta t` at `z` is
that of `L.reducedSigma` at `z + t`, shifted by the constant `-π conj(t) / area(ℂ/Λ)` coming
from the exponential factor. -/
theorem logDeriv_translatedTheta {t z : ℂ} (ht : t ∉ L.lattice) (hzt : z + t ∉ L.lattice) :
    logDeriv (L.translatedTheta t) z =
      logDeriv L.reducedSigma (z + t) - ↑π / ↑(ZLattice.covolume L.lattice) * conj t := by
  rw [L.logDeriv_translatedTheta_eq_logDeriv_twistedTranslate ht,
    TauCeti.AppellHumbertData.logDeriv_twistedTranslate _ (L.differentiable_reducedSigma _)
      (mt L.reducedSigma_eq_zero_iff.mp hzt), ZLattice.form_sigmaSignData_apply, mul_one]

/-- For `t ∉ Λ` and `z + t ∉ Λ`, the second logarithmic derivative of `L.translatedTheta t` is
`-℘[L] (z + t) - L.sigmaCorrection`. -/
theorem hasDerivAt_logDeriv_translatedTheta {t z : ℂ} (ht : t ∉ L.lattice)
    (hzt : z + t ∉ L.lattice) :
    HasDerivAt (logDeriv (L.translatedTheta t)) (-℘[L] (z + t) - L.sigmaCorrection) z := by
  rw [L.logDeriv_translatedTheta_eq_logDeriv_twistedTranslate ht]
  exact TauCeti.AppellHumbertData.hasDerivAt_logDeriv_twistedTranslate _
    (Eventually.of_forall L.differentiable_reducedSigma) (mt L.reducedSigma_eq_zero_iff.mp hzt)
    (L.hasDerivAt_logDeriv_reducedSigma hzt)

/-- For `t ∉ Λ`, `w + t ∉ Λ` and `z + t ∉ Λ`,
`(θ' / θ)'(w) - (θ' / θ)'(z) = ℘(z + t) - ℘(w + t)`: the constant `L.sigmaCorrection` cancels. -/
theorem deriv_logDeriv_translatedTheta_sub_deriv_logDeriv_translatedTheta {t w z : ℂ}
    (ht : t ∉ L.lattice) (hwt : w + t ∉ L.lattice) (hzt : z + t ∉ L.lattice) :
    deriv (logDeriv (L.translatedTheta t)) w - deriv (logDeriv (L.translatedTheta t)) z =
      ℘[L] (z + t) - ℘[L] (w + t) := by
  rw [(L.hasDerivAt_logDeriv_translatedTheta ht hwt).deriv,
    (L.hasDerivAt_logDeriv_translatedTheta ht hzt).deriv]
  ring

/-- At a half-period `2 * t ∈ Λ`, `(θ' / θ)(0) = 0`, since `L.translatedTheta t` is even. -/
theorem logDeriv_translatedTheta_zero_of_two_mul_mem {t : ℂ} (h2t : 2 * t ∈ L.lattice) :
    logDeriv (L.translatedTheta t) 0 = 0 := by
  rw [logDeriv_apply, (L.translatedTheta_even h2t).deriv_zero, zero_div]

/-- At a half-period `2 * t ∈ Λ`, the Taylor series of `L.translatedTheta t` at `0` has no linear
term, since `L.translatedTheta t` is even. -/
theorem coeff_one_taylorSeries_translatedTheta {t : ℂ} (h2t : 2 * t ∈ L.lattice) :
    PowerSeries.coeff 1 (TauCeti.taylorSeries (L.translatedTheta t) 0) = 0 := by
  rw [((L.differentiable_translatedTheta t).analyticAt 0).coeff_taylorSeries_eq_iteratedDeriv_div,
    iteratedDeriv_one, (L.translatedTheta_even h2t).deriv_zero, zero_div]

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
  have hld_an : AnalyticAt ℂ (logDeriv (L.translatedTheta t)) 0 := hθ_an.logDeriv hθ0
  have hx_an : AnalyticAt ℂ (L.translatedX t) 0 := L.analyticAt_translatedX (by simpa using ht)
  have hev : deriv (logDeriv (L.translatedTheta t)) =ᶠ[𝓝 0]
      (fun _ ↦ -℘[L] t - L.sigmaCorrection) - L.translatedX t := by
    filter_upwards [(L.isOpen_setOf_add_notMem_lattice t).mem_nhds (by simpa using ht)] with w hw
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
  simpa [PowerSeries.coeff_derivative, PowerSeries.coeff_zero_eq_constantCoeff,
    TauCeti.constantCoeff_taylorSeries, L.translatedX_zero] using h

/-- For `t ∉ Λ`, the formal negative logarithm `g = -logOf Θ` of the Taylor series `Θ` at `0` of
`L.translatedTheta t` satisfies `g'' = C (℘(t) + s₂) + taylorSeries (L.translatedX t) 0`. -/
theorem derivative_derivative_neg_logOf_taylorSeries_translatedTheta {t : ℂ}
    (ht : t ∉ L.lattice) :
    PowerSeries.derivative (PowerSeries.derivative
        (-PowerSeries.logOf (TauCeti.taylorSeries (L.translatedTheta t) 0))) =
      PowerSeries.C (℘[L] t + L.sigmaCorrection) + TauCeti.taylorSeries (L.translatedX t) 0 := by
  have hθ : AnalyticAt ℂ (L.translatedTheta t) 0 :=
    (L.differentiable_translatedTheta t).analyticAt 0
  rw [map_neg, map_neg, ← PowerSeries.logDeriv_def,
    ← hθ.taylorSeries_logDeriv (L.translatedTheta_zero ht),
    L.derivative_taylorSeries_logDeriv_translatedTheta ht]
  simp only [map_add, map_sub, map_neg]
  ring

/-- The identity `g'' = C (℘(t) + s₂) + taylorSeries (L.translatedX t) 0` for `g = -logOf Θ`,
with the coefficients of `Θ` read through a ring homomorphism `ι` from `ℂ` to a `ℚ`-algebra. -/
theorem derivative_derivative_neg_logOf_map_taylorSeries_translatedTheta {B : Type*}
    [CommRing B] [Algebra ℚ B] (ι : ℂ →+* B) {t : ℂ} (ht : t ∉ L.lattice) :
    PowerSeries.derivative (PowerSeries.derivative
        (-PowerSeries.logOf ((TauCeti.taylorSeries (L.translatedTheta t) 0).map ι))) =
      PowerSeries.C (ι (℘[L] t + L.sigmaCorrection)) +
        (TauCeti.taylorSeries (L.translatedX t) 0).map ι := by
  have h₁ := L.constantCoeff_map_taylorSeries_translatedTheta ht (RingHom.id ℂ)
  rw [PowerSeries.map_id, id_eq] at h₁
  rw [← PowerSeries.map_logOf ι h₁, ← map_neg, PowerSeries.derivative_map,
    PowerSeries.derivative_map, L.derivative_derivative_neg_logOf_taylorSeries_translatedTheta ht,
    map_add, PowerSeries.map_C]

end PeriodPair
