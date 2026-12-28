/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Examples.Probability.StationaryProcess.LorentzianSpectrum
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Stationary families that are not continuous

Adding to a stationary family `X : ℝ → E` an orthonormal family indexed by time and orthogonal to
`X` (`TauCeti.Examples.addNoise`) gives a stationary family whose autocovariance differs from that
of `X` only at lag `0`, where it is larger by `1`. If `X` is continuous, the new autocovariance is
not, so the spectral measure of the new family is `0` by convention. This shows that continuity at
`0` cannot be dropped from the spectral theory of stationary families:

* the spectral measure does not represent the autocovariance at lag `0`
  (`TauCeti.Examples.autocov_addNoise_zero_ne_integral`), so
  `TauCeti.IsInnerStationary.autocov_eq_integral_spectralMeasure` fails. For `X = 0` the new
  family is an orthonormal family indexed by time;
* if the autocovariance of `X` is integrable and `X 0 ≠ 0`, then the autocovariance of the new
  family is integrable with the same nonzero Fourier transform, which is not the density of its
  spectral measure (`TauCeti.Examples.spectralMeasure_addNoise_ne_withDensity_fourier`), so
  `TauCeti.IsInnerStationary.spectralMeasure_eq_withDensity_fourier` fails.
-/

public section

noncomputable section

open Complex MeasureTheory Real
open scoped FourierTransform InnerProductSpace NNReal

namespace TauCeti.Examples

variable {E : Type*}

/-- The family `X` plus an orthonormal family indexed by time and orthogonal to `X`. -/
def addNoise (X : ℝ → E) (t : ℝ) : WithLp 2 (E × lp (fun _ : ℝ ↦ ℂ) 2) :=
  WithLp.toLp 2 (X t, lp.single 2 t 1)

theorem addNoise_apply (X : ℝ → E) (t : ℝ) :
    addNoise X t = WithLp.toLp 2 (X t, lp.single 2 t 1) :=
  (rfl)

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- The noise contributes to the inner products only at equal times. -/
theorem inner_addNoise (X : ℝ → E) (s t : ℝ) :
    ⟪addNoise X s, addNoise X t⟫_ℂ = ⟪X s, X t⟫_ℂ + if t - s = 0 then 1 else 0 := by
  simp [addNoise_apply, WithLp.prod_inner_apply, lp.inner_single_left, Pi.single_apply, sub_eq_zero,
    eq_comm]

/-- Adding noise to a stationary family gives a stationary family. -/
theorem _root_.TauCeti.IsInnerStationary.addNoise (hX : IsInnerStationary ℂ X) :
    IsInnerStationary ℂ (addNoise X) :=
  isInnerStationary_iff.mpr fun s t ↦ by
    rw [inner_addNoise, inner_addNoise, isInnerStationary_iff.1 hX s t, sub_zero]

/-- Adding noise changes the autocovariance only at lag `0`. -/
theorem autocov_addNoise (X : ℝ → E) (τ : ℝ) :
    autocov (addNoise X) τ = autocov X τ + if τ = 0 then 1 else 0 := by
  rw [autocov_def, autocov_def, inner_addNoise, sub_zero]

/-- Adding noise does not change the autocovariance almost everywhere. -/
theorem autocov_addNoise_ae_eq (X : ℝ → E) : autocov (addNoise X) =ᵐ[volume] autocov X := by
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with τ hτ
  simp [autocov_addNoise, hτ]

/-- If the autocovariance of `X` is continuous, that of `X` with noise is not, so its spectral
measure is `0`. -/
theorem spectralMeasure_addNoise (hX : Continuous (autocov X)) :
    spectralMeasure (addNoise X) = 0 := by
  rw [spectralMeasure_def]
  refine bochnerMeasure_eq_zero_of_not fun h ↦ ?_
  have hs : Continuous fun τ : ℝ ↦ autocov (addNoise X) (-τ) - autocov X (-τ) :=
    h.1.sub (hX.comp continuous_neg)
  have h0 := congr_fun (hs.ext_on (dense_compl_singleton (0 : ℝ)) continuous_const
    (g := fun _ ↦ 0) fun τ hτ ↦ by simpa [autocov_addNoise] using hτ) 0
  simp [-autocov_zero, autocov_addNoise] at h0

/-- The spectral measure of a family with noise does not represent its autocovariance at lag `0`:
`TauCeti.IsInnerStationary.autocov_eq_integral_spectralMeasure` needs continuity at `0`. -/
theorem autocov_addNoise_zero_ne_integral (hX : Continuous (autocov X)) :
    autocov (addNoise X) 0 ≠
      ∫ ξ, cexp (2 * π * ξ * (0 : ℝ) * I) ∂spectralMeasure (addNoise X) := by
  rw [spectralMeasure_addNoise hX, integral_zero_measure, autocov_zero]
  have h : addNoise X 0 ≠ 0 := fun h ↦ by
    simpa [addNoise_apply] using congr(($h).snd (0 : ℝ))
  simpa using h

-- For `X = 0` the family is orthonormal, with autocovariance `1` at lag `0` and `0` elsewhere.
example (τ : ℝ) : autocov (addNoise (0 : ℝ → ℂ)) τ = if τ = 0 then 1 else 0 := by
  rw [autocov_addNoise, autocov_def, Pi.zero_apply, inner_zero_left, zero_add]

/-- If `X` is continuous with an integrable autocovariance and `X 0 ≠ 0`, the Fourier transform of
the autocovariance of `X` with noise is not the density of its spectral measure:
`TauCeti.IsInnerStationary.spectralMeasure_eq_withDensity_fourier` needs continuity at `0`. -/
theorem spectralMeasure_addNoise_ne_withDensity_fourier (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (hC : Integrable (autocov X)) (h0 : X 0 ≠ 0) :
    spectralMeasure (addNoise X) ≠
      volume.withDensity fun ξ ↦ ENNReal.ofReal (𝓕 (autocov (addNoise X)) ξ).re := by
  simp_rw [spectralMeasure_addNoise (hX.continuous_of_continuousAt_zero hc).autocov,
    Real.fourier_congr_ae (autocov_addNoise_ae_eq X),
    ← hX.spectralMeasure_eq_withDensity_fourier hc hC]
  intro h
  have hu := hX.spectralMeasure_real_univ hc
  rw [← h, measureReal_zero_apply] at hu
  exact h0 (by simpa using hu.symm)

-- The hypotheses of the last theorem are satisfied by a family with a Lorentzian spectrum.
example : ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (Y : ℝ → H),
    IsInnerStationary ℂ Y ∧ Integrable (autocov Y) ∧
      spectralMeasure Y ≠ volume.withDensity fun ξ ↦ ENNReal.ofReal (𝓕 (autocov Y) ξ).re := by
  let μ := ProbabilityTheory.cauchyMeasure 0 (1 / (2 * NNReal.pi))
  let X (t : ℝ) := μ.expLp (2 * π * t)
  have hC : autocov X = fun τ : ℝ ↦ ((Real.exp (-(1 * |τ|)) : ℝ) : ℂ) := by
    simpa using autocov_expLp_cauchyMeasure 1
  have hX : IsInnerStationary ℂ X := μ.isInnerStationary_expLp
  have hint : Integrable (autocov X) := hC ▸ (integrable_exp_neg_mul_abs one_pos).ofReal
  have hc : ContinuousAt X 0 := by
    rw [← hX.continuousAt_autocov_zero_iff, hC]
    fun_prop
  have h0 : X 0 ≠ 0 := fun h ↦ by simpa [autocov_def, h] using congr_fun hC 0
  exact ⟨_, _, _, addNoise X, hX.addNoise, hint.congr (autocov_addNoise_ae_eq X).symm,
    spectralMeasure_addNoise_ne_withDensity_fourier hX hc hint h0⟩

end TauCeti.Examples
