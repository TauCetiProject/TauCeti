/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Probability.StationaryProcess.WienerKhinchin
import TauCeti.Examples.Probability.StationaryProcess.LorentzianSpectrum
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Stationary families that are not continuous

Adding to a stationary family `X : ℝ → E` an orthonormal family indexed by time and orthogonal to
`X` (`TauCeti.Examples.addNoise`) gives a stationary family whose autocovariance differs from that
of `X` only at lag `0`, where it is larger by `1`. The new family is nowhere continuous
(`TauCeti.Examples.not_continuousAt_addNoise`). If the autocovariance of `X` is continuous at `0`,
the new autocovariance is not (`ContinuousAt.not_continuousAt_autocov_addNoise`), so the spectral
measure of the new family is `0` by convention (`ContinuousAt.spectralMeasure_addNoise`). This shows
that continuity at `0` cannot be dropped from the spectral theory of stationary families:

* the spectral measure does not represent the autocovariance at lag `0`
  (`ContinuousAt.autocov_addNoise_zero_ne_integral`), so
  `TauCeti.IsInnerStationary.autocov_eq_integral_spectralMeasure` fails. For `X = 0` the new
  family is an orthonormal family indexed by time;
* if `X` is continuous at `0`, its autocovariance is integrable and `X 0 ≠ 0`, then the
  autocovariance of the new family is integrable with the same nonzero Fourier transform, which is
  not the density of its spectral measure
  (`TauCeti.Examples.spectralMeasure_addNoise_ne_withDensity_fourier`), so
  `TauCeti.IsInnerStationary.spectralMeasure_eq_withDensity_fourier` fails.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Topology
open scoped FourierTransform InnerProductSpace NNReal

namespace TauCeti.Examples

variable {E : Type*}

/-- The family `X` plus an orthonormal family indexed by time and orthogonal to `X`. -/
def addNoise (X : ℝ → E) (t : ℝ) : WithLp 2 (E × lp (fun _ : ℝ ↦ ℂ) 2) :=
  WithLp.toLp 2 (X t, lp.single 2 t 1)

theorem addNoise_apply (X : ℝ → E) (t : ℝ) :
    addNoise X t = WithLp.toLp 2 (X t, lp.single 2 t 1) :=
  (rfl)

/-- A family with noise is not continuous at any time. -/
theorem not_continuousAt_addNoise [TopologicalSpace E] (X : ℝ → E) (t : ℝ) :
    ¬ContinuousAt (addNoise X) t := by
  intro h
  -- The noise at time `t` has inner product `1` with itself and `0` with the noise at other times.
  have hs : ContinuousAt (fun s ↦ ⟪(addNoise X t).snd, (addNoise X s).snd⟫_ℂ) t :=
    continuousAt_const.inner (𝕜 := ℂ) ((WithLp.continuous_snd 2 _ _).continuousAt.comp h)
  have h1 := tendsto_nhds_unique_of_eventuallyEq (hs.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds (x := (0 : ℂ))) <| by
      filter_upwards [self_mem_nhdsWithin (s := {t}ᶜ)] with s hst
      simpa [addNoise_apply, lp.inner_single_left, Pi.single_apply] using Ne.symm hst
  simp [addNoise_apply] at h1

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- The noise contributes to the inner products only at equal times. -/
theorem inner_addNoise (X : ℝ → E) (s t : ℝ) :
    ⟪addNoise X s, addNoise X t⟫_ℂ = ⟪X s, X t⟫_ℂ + if t - s = 0 then 1 else 0 := by
  simp [addNoise_apply, WithLp.prod_inner_apply, lp.inner_single_left, Pi.single_apply, sub_eq_zero,
    eq_comm]

/-- Adding noise to a stationary family gives a stationary family. -/
theorem isInnerStationary_addNoise (hX : IsInnerStationary ℂ X) :
    IsInnerStationary ℂ (addNoise X) :=
  isInnerStationary_iff.mpr fun s t ↦ by
    rw [inner_addNoise, inner_addNoise, isInnerStationary_iff.1 hX s t, sub_zero]

/-- Adding noise changes the autocovariance only at lag `0`. -/
theorem autocov_addNoise (X : ℝ → E) (τ : ℝ) :
    autocov (addNoise X) τ = autocov X τ + if τ = 0 then 1 else 0 := by
  rw [autocov_def, autocov_def, inner_addNoise, sub_zero]

/-- Adding noise does not change the autocovariance almost everywhere, for a measure without
atoms. -/
theorem autocov_addNoise_ae_eq (μ : Measure ℝ) [NullSingletonClass μ] (X : ℝ → E) :
    autocov (addNoise X) =ᵐ[μ] autocov X := by
  filter_upwards [Measure.ae_ne μ (0 : ℝ)] with τ hτ
  simp [autocov_addNoise, hτ]

/-- If the autocovariance of `X` is continuous at `0`, that of `X` with noise is not. -/
theorem _root_.ContinuousAt.not_continuousAt_autocov_addNoise (hX : ContinuousAt (autocov X) 0) :
    ¬ContinuousAt (autocov (addNoise X)) 0 := by
  intro h
  have h0 := tendsto_nhds_unique_of_eventuallyEq (h.tendsto.mono_left nhdsWithin_le_nhds)
    (hX.tendsto.mono_left nhdsWithin_le_nhds) <| by
      filter_upwards [self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ)] with τ hτ
      simpa [autocov_addNoise] using hτ
  simp [-autocov_zero, autocov_addNoise] at h0

/-- If the autocovariance of `X` is continuous at `0`, that of `X` with noise is not, so its
spectral measure is `0`. -/
theorem _root_.ContinuousAt.spectralMeasure_addNoise (hX : ContinuousAt (autocov X) 0) :
    spectralMeasure (addNoise X) = 0 := by
  rw [spectralMeasure_def]
  refine bochnerMeasure_eq_zero_of_not fun h ↦ hX.not_continuousAt_autocov_addNoise ?_
  simpa only [Function.comp_def, neg_neg] using (h.1.comp continuous_neg).continuousAt (x := 0)

/-- The spectral measure of a family with noise does not represent its autocovariance at lag `0`:
`TauCeti.IsInnerStationary.autocov_eq_integral_spectralMeasure` needs continuity at `0`. -/
theorem _root_.ContinuousAt.autocov_addNoise_zero_ne_integral (hX : ContinuousAt (autocov X) 0) :
    autocov (addNoise X) 0 ≠
      ∫ ξ, cexp (2 * π * ξ * (0 : ℝ) * I) ∂spectralMeasure (addNoise X) := by
  rw [hX.spectralMeasure_addNoise, integral_zero_measure, autocov_zero]
  have h : addNoise X 0 ≠ 0 := fun h ↦ by
    simpa [addNoise_apply] using congr(($h).snd (0 : ℝ))
  simpa using h

-- For `X = 0` the family is orthonormal, with autocovariance `1` at lag `0` and `0` elsewhere.
example (τ : ℝ) : autocov (addNoise (0 : ℝ → ℂ)) τ = if τ = 0 then 1 else 0 := by
  rw [autocov_addNoise, autocov_def, Pi.zero_apply, inner_zero_left, zero_add]

/-- If `X` is stationary and continuous at `0` with an integrable autocovariance and `X 0 ≠ 0`, the
Fourier transform of the autocovariance of `X` with noise is not the density of its spectral
measure: `TauCeti.IsInnerStationary.spectralMeasure_eq_withDensity_fourier` needs continuity at
`0`. -/
theorem spectralMeasure_addNoise_ne_withDensity_fourier (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (hC : Integrable (autocov X)) (h0 : X 0 ≠ 0) :
    spectralMeasure (addNoise X) ≠
      volume.withDensity fun ξ ↦ ENNReal.ofReal (𝓕 (autocov (addNoise X)) ξ).re := by
  simp_rw [(hX.continuousAt_autocov_zero_iff.2 hc).spectralMeasure_addNoise,
    Real.fourier_congr_ae (autocov_addNoise_ae_eq volume X),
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
  exact ⟨_, _, _, addNoise X, isInnerStationary_addNoise hX,
    hint.congr (autocov_addNoise_ae_eq volume X).symm,
    spectralMeasure_addNoise_ne_withDensity_fourier hX hc hint h0⟩

end TauCeti.Examples
