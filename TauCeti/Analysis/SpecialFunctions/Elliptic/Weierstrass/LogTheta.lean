/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.AppellHumbert.Translation
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Weierstrass.ReducedSigma
public import TauCeti.Analysis.Calculus.LogDeriv.TaylorSeries
import TauCeti.Analysis.Calculus.LogDeriv
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.LogDeriv

/-!
# The logarithmic second derivative of a translated theta function

The formal negative logarithm of reduced sigma, twisted by a translation off the period lattice
and normalized to have value one, has second derivative `g''(0) + x`, where `x` is Weierstrass
`℘` at the translated argument minus its value at the translation point. In particular this gives
logarithmic Taylor series at the origin for the theta function attached to a nonzero half-period.
The normalized translation contributes only a linear term to the logarithm.

This is the logarithmic identity `New.CMLattice.derivative_derivative_negLogTheta` of
[lsernau/grh-lean][short-proof]. The proof here uses the classical Weierstrass identity
`(σ'/σ)' = -℘` and the quadratic correction to reduced sigma, rather than the theta addition
formula. See also A. Weil, *Elliptic Functions according to Eisenstein and Kronecker* (1976).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/CM/Integrality/LogTheta.lean
-/

public section

open Complex Filter TauCeti
open scoped Topology

namespace PeriodPair

variable (L : PeriodPair)

/-- The logarithmic derivative of reduced sigma is the Weierstrass zeta function with its
linear correction, away from the period lattice. -/
theorem logDeriv_reducedSigma {z : ℂ} (hz : z ∉ L.lattice) :
    logDeriv L.reducedSigma z = L.weierstrassZeta z - L.sigmaCorrection * z := by
  have h : HasDerivAt (fun w : ℂ ↦ -(L.sigmaCorrection * w ^ 2 / 2))
      (-(L.sigmaCorrection * z)) z := by
    convert (((hasDerivAt_id z).pow 2).const_mul L.sigmaCorrection |>.div_const 2).neg using 1
    · rfl
    · simp only [id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, mul_one]
      ring
  rw [funext L.reducedSigma_def, TauCeti.logDeriv_cexp_mul (L.weierstrassSigma_ne_zero hz)
    (L.differentiable_weierstrassSigma z) h.differentiableAt, h.deriv,
    L.logDeriv_weierstrassSigma hz]
  ring

/-- Minus the derivative of the logarithmic derivative of reduced sigma is `℘` plus the
quadratic correction coefficient, away from the period lattice. -/
theorem hasDerivAt_logDeriv_reducedSigma {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (logDeriv L.reducedSigma) (-(℘[L] z + L.sigmaCorrection)) z := by
  have h := (L.hasDerivAt_weierstrassZeta hz).sub ((hasDerivAt_id z).const_mul L.sigmaCorrection)
  have he : -℘[L] z - L.sigmaCorrection * 1 = -(℘[L] z + L.sigmaCorrection) := by ring
  refine (he ▸ h).congr_of_eventuallyEq ?_
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
  exact L.logDeriv_reducedSigma hw

/-- Twisted translation shifts the argument of the logarithmic second derivative of reduced
sigma. Its exponential factor has constant logarithmic derivative. -/
theorem hasDerivAt_logDeriv_twistedTranslate_reducedSigma {t z : ℂ} (hz : z + t ∉ L.lattice) :
    HasDerivAt (logDeriv ((ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma))
      (-(℘[L] (z + t) + L.sigmaCorrection)) z := by
  let D := ZLattice.sigmaSignData L.lattice
  let h (w : ℂ) := -(D.form t w + D.form t t / 2)
  have hlin (w : ℂ) : HasDerivAt h (-D.form t 1) w := by
    have he : h = fun v ↦ -(D.form t 1 * v + D.form t t / 2) := by
      funext v
      simp [h, D, ZLattice.form_sigmaSignData_apply, mul_assoc]
    rw [he]
    convert ((hasDerivAt_id w).const_mul (D.form t 1) |>.add_const (D.form t t / 2)).neg using 1
    · rfl
    · simp
  have htranslate (w : ℂ) : HasDerivAt (fun v : ℂ ↦ v + t) 1 w :=
    (hasDerivAt_id w).add_const t
  have hshift : HasDerivAt (fun w ↦ logDeriv L.reducedSigma (w + t))
      (-(℘[L] (z + t) + L.sigmaCorrection)) z := by
    simpa only [mul_one, Function.comp_def] using
      (L.hasDerivAt_logDeriv_reducedSigma hz).comp z (htranslate z)
  refine (hshift.const_add (-D.form t 1)).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ w in 𝓝 z, w + t ∉ L.lattice :=
    (continuousAt_id.add continuousAt_const).preimage_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hz)
  have hD : D.twistedTranslate t L.reducedSigma =
      fun w ↦ exp (h w) * (L.reducedSigma ∘ (· + t)) w :=
    funext fun _ ↦ D.twistedTranslate_apply _ _ _
  filter_upwards [hnear] with w hw
  rw [hD, TauCeti.logDeriv_cexp_mul (by simpa using hw)
    (L.differentiable_reducedSigma.differentiableAt.comp w (htranslate w).differentiableAt)
    (hlin w).differentiableAt, (hlin w).deriv,
    logDeriv_comp (L.differentiable_reducedSigma _) (htranslate w).differentiableAt,
    (htranslate w).deriv, mul_one]

/-- For the normalized twisted translate `θ` of reduced sigma at `t ∉ Λ`, the second derivative
of its formal negative logarithm is the sum of its constant term `℘(t) + s₂` and the Taylor
series of `z ↦ ℘(z + t) - ℘(t)`. The translation need not be a half-period. -/
theorem derivative_derivative_neg_logOf_taylorSeries_twistedTranslate_reducedSigma {t : ℂ}
    (ht : t ∉ L.lattice) :
    let F := (ZLattice.sigmaSignData L.lattice).twistedTranslate t L.reducedSigma
    let θ := fun z ↦ F z / F 0
    let g := -PowerSeries.logOf (taylorSeries θ 0)
    PowerSeries.derivative (PowerSeries.derivative g) =
      PowerSeries.C (℘[L] t + L.sigmaCorrection) +
        taylorSeries (fun z ↦ ℘[L] (z + t) - ℘[L] t) 0 := by
  intro F θ g
  let D := ZLattice.sigmaSignData L.lattice
  have hF : Differentiable ℂ F := by
    have hF_eq : F = fun z ↦ exp (-(D.form t z + D.form t t / 2)) * L.reducedSigma (z + t) :=
      funext (D.twistedTranslate_apply t L.reducedSigma)
    rw [hF_eq]
    simp only [D, ZLattice.form_sigmaSignData_apply]
    fun_prop
  have hF₀ : F 0 ≠ 0 := by
    simp [F, TauCeti.AppellHumbertData.twistedTranslate_apply, ht]
  have hθ : AnalyticAt ℂ θ 0 := (hF.div_const (F 0)).analyticAt 0
  have hθ₀ : θ 0 = 1 := div_self hF₀
  have hlog : logDeriv θ = logDeriv F := by
    funext z
    simp only [θ, div_eq_mul_inv, logDeriv_mul_const z _ (inv_ne_zero hF₀)]
  have hnear : ∀ᶠ z : ℂ in 𝓝 0, z + t ∉ L.lattice :=
    (continuousAt_id.add continuousAt_const).preimage_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds (by simpa using ht))
  have he : -(deriv (logDeriv θ)) =ᶠ[𝓝 0] fun z ↦ ℘[L] (z + t) + L.sigmaCorrection := by
    filter_upwards [hnear] with z hz
    simp only [Pi.neg_apply, hlog, (L.hasDerivAt_logDeriv_twistedTranslate_reducedSigma hz).deriv,
      neg_neg, F]
  have hp : AnalyticAt ℂ (fun z ↦ ℘[L] (z + t)) 0 :=
    (L.analyticOnNhd_weierstrassP t ht).comp_of_eq (analyticAt_id.add analyticAt_const) (zero_add t)
  have hdiff : AnalyticAt ℂ (fun z ↦ ℘[L] (z + t) - ℘[L] t) 0 := hp.sub analyticAt_const
  have hsum : (fun z ↦ ℘[L] (z + t) + L.sigmaCorrection) =
      (fun _ ↦ ℘[L] t + L.sigmaCorrection) + fun z ↦ ℘[L] (z + t) - ℘[L] t := by
    funext z
    simp only [Pi.add_apply]
    ring
  have han := hθ.logDeriv (hθ₀ ▸ one_ne_zero)
  simp only [g, map_neg, ← PowerSeries.logDeriv_def, ← hθ.taylorSeries_logDeriv hθ₀,
    derivative_taylorSeries han]
  rw [← taylorSeries_neg, taylorSeries_congr he, hsum,
    taylorSeries_add analyticAt_const hdiff, taylorSeries_const]

end PeriodPair
