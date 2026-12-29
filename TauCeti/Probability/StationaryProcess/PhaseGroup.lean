/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PhaseGroup
public import TauCeti.Probability.StationaryProcess.Spectral.Measure
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Spectral measures of orbits of Fourier multiplier groups

Let `ω` be a continuous real phase on a Euclidean space. The orbit `t ↦ exp (itω(D)) f` of `f ∈ L²`
under the unitary group of `TauCeti.phasePropagator` has an explicit spectral measure.

## Main results

* `ContinuousMap.spectralMeasure_phasePropagator`: it is the image of the energy density
  `‖𝓕 f ξ‖² dξ` under `ξ ↦ ω ξ / (2π)`.
* `MeasureTheory.Lp.spectralMeasure_translateLp`: the phase `ω ξ = 2πξ` on the line gives the
  translations `f ↦ f (· + t)`, so the spectral measure of a finite-energy signal under time shifts
  is its energy spectral density `‖𝓕 f ξ‖² dξ`.
-/

public section

noncomputable section

open Complex MeasureTheory Real
open scoped ENNReal FourierTransform InnerProductSpace

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The orbit of `f ∈ L²` under the unitary group `exp (itω(D))` with continuous real phase `ω` has
as its spectral measure the image of the energy density `‖𝓕 f ξ‖² dξ` under `ξ ↦ ω ξ / (2π)`. -/
@[simp]
theorem _root_.ContinuousMap.spectralMeasure_phasePropagator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ω : C(E, ℝ)) (f : Lp F 2 (volume : Measure E)) :
    spectralMeasure (fun t ↦ phasePropagator F ω t f) =
      (volume.withDensity fun ξ ↦ ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ₑ ^ 2).map
        fun ξ ↦ ω ξ / (2 * π) := by
  set g : Lp F 2 (volume : Measure E) := 𝓕 f
  have hg := Lp.aestronglyMeasurable g
  have : IsFiniteMeasure (volume.withDensity fun ξ ↦ ‖g ξ‖ₑ ^ 2) :=
    isFiniteMeasure_withDensity (hg.memLp_two_iff_lintegral_enorm_sq_lt_top.1 (Lp.memLp g)).ne
  refine (Measure.eq_spectralMeasure _ fun τ ↦ ?_).symm
  rw [autocov_def, phasePropagator_zero, ContinuousLinearMap.id_apply, ← Lp.inner_fourier_eq,
    L2.inner_def, integral_map (Measurable.aemeasurable (by fun_prop))
      (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_withDensity_eq_integral_toReal_smul₀ (hg.eNorm.pow_const 2)
      (.of_forall fun _ ↦ ENNReal.pow_lt_top eNorm_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fourier_phasePropagator ω τ f] with ξ hξ
  have hphase : 2 * (π : ℂ) * ((ω ξ / (2 * π) : ℝ) : ℂ) * τ = ((τ * ω ξ : ℝ) : ℂ) := by
    push_cast
    field_simp
  rw [hξ, inner_smul_right, inner_self_eq_norm_sq_to_K, phaseSymbol_apply, hphase]
  simp [g, mul_comm]

/-- **The energy spectral density.** The spectral measure of the time shifts `t ↦ f (· + t)` of a
finite-energy signal `f ∈ L²(ℝ)` has density `‖𝓕 f ξ‖²`. -/
@[simp]
theorem _root_.MeasureTheory.Lp.spectralMeasure_translateLp (f : Lp F 2 (volume : Measure ℝ)) :
    spectralMeasure (fun t ↦ volume.translateLp 2 t f) =
      volume.withDensity fun ξ ↦ ‖(𝓕 f : Lp F 2 (volume : Measure ℝ)) ξ‖ₑ ^ 2 := by
  let ω : C(ℝ, ℝ) := ⟨fun ξ ↦ 2 * π * ξ, by fun_prop⟩
  have h (t : ℝ) : volume.translateLp 2 t f = phasePropagator F ω t f := by
    simpa using (phasePropagator_eq_translateLp (v := 1) (by simp [ω]) t f).symm
  simp_rw [h, ω.spectralMeasure_phasePropagator]
  simp [ω, Real.pi_ne_zero]

end TauCeti
