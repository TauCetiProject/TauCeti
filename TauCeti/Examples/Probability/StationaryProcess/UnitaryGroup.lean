/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.PhaseGroup
public import TauCeti.Examples.Dynamics.Ergodic.TwistedAverage
public import TauCeti.Probability.StationaryProcess.UnitaryGroup
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Spectral measures of orbits of concrete unitary groups

Two unitary groups whose orbits have explicit spectral measures.

* **Discrete spectrum.** Under the translation flow of the circle `ℝ/ℤ`, the mode
  `e_n(x) = exp (2πinx)` of `L²` satisfies `U_t e_n = exp (2πint) e_n`, so its orbit is the tone of
  frequency `n` and its spectral measure is `δ_n`. In angular frequency this is `δ_{2πn}`.
* **Fourier multipliers.** For a real phase `ω` on a Euclidean space, the orbit of `f ∈ L²` under
  `exp (itω(D))` has as its spectral measure the image of the energy density `‖𝓕 f ξ‖² dξ` under
  `ξ ↦ ω ξ / (2π)`. The phase `ω ξ = 2πξ` on the line gives the translations `f ↦ f (· + t)`: the
  spectral measure of a finite-energy signal under time shifts is its energy spectral density
  `‖𝓕 f ξ‖² dξ`.
-/

public section

noncomputable section

open Complex MeasureTheory Real
open scoped ENNReal FourierTransform InnerProductSpace

namespace TauCeti.Examples

/-! ### The translation flow of the circle -/

section Circle

open TauCeti.Semigroups.StronglyContinuousGroup TwistedAverageCircleChecks

/-- Under the translation flow of the circle, the orbit of the mode `e_n` has spectral measure
`δ_n`. -/
theorem spectralMeasure_circleFlow_mode (n : ℤ) :
    spectralMeasure (fun t ↦ circleFlow t (mode n)) = Measure.dirac (n : ℝ) := by
  have h := (circleFlow_isUnitary.spectralMeasure_orbit_eq_smul_dirac_iff (mode n) n).2
    (mode_mem_eigenspace n)
  simpa [(AddCircle.orthonormal_fourier (T := 1)).1 n] using h

-- In angular frequency the spectral measure of `e_n` is `δ_{2πn}`.
example (n : ℤ) :
    (spectralMeasure fun t ↦ circleFlow t (mode n)).map (2 * π * ·) =
      Measure.dirac (2 * π * n) :=
  circleFlow_isUnitary.map_spectralMeasure_orbit _ (inner_koopmanGroup_fourierLp_eq_charFun n)

-- The projection of `e_n` onto the eigenspace of its own frequency has squared norm `δ_n({n}) = 1`.
example (n : ℤ) :
    ‖(circleFlow.eigenspace circleFlow_isUnitary.isComplexLinear (2 * π * n)).starProjection
      (mode n)‖ ^ 2 = 1 := by
  rw [← circleFlow_isUnitary.measureReal_spectralMeasure_orbit_singleton,
    spectralMeasure_circleFlow_mode]
  simp

end Circle

/-! ### Fourier multipliers and translations -/

/-- The orbit of `f ∈ L²` under the unitary group `exp (itω(D))` with real phase `ω` has as its
spectral measure the image of the energy density `‖𝓕 f ξ‖² dξ` under `ξ ↦ ω ξ / (2π)`. -/
theorem spectralMeasure_phasePropagator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (ω : C(E, ℝ)) (f : Lp F 2 (volume : Measure E)) :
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

/-- **The energy spectral density.** The time shifts `t ↦ f (· + t)` of a finite-energy signal
`f ∈ L²(ℝ)` form a stationary family whose spectral measure has density `‖𝓕 f ξ‖²`. -/
theorem spectralMeasure_translateLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (f : Lp F 2 (volume : Measure ℝ)) :
    spectralMeasure (fun t ↦ volume.translateLp 2 t f) =
      volume.withDensity fun ξ ↦ ‖(𝓕 f : Lp F 2 (volume : Measure ℝ)) ξ‖ₑ ^ 2 := by
  let ω : C(ℝ, ℝ) := ⟨fun ξ ↦ 2 * π * ξ, by fun_prop⟩
  have h (t : ℝ) : volume.translateLp 2 t f = phasePropagator F ω t f := by
    refine (Lp.fourierTransformₗᵢ ℝ F).injective (Lp.ext ?_)
    filter_upwards [Lp.coeFn_fourier_translateLp t f, coeFn_fourier_phasePropagator ω t f]
      with ξ h₁ h₂
    have hphase : 2 * π * ⟪t, ξ⟫_ℝ = t * ω ξ := by
      simp only [ω, Real.inner_apply, ContinuousMap.coe_mk]
      ring
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [Real.fourierChar_apply, phaseSymbol_apply, hphase]
  simp_rw [h, spectralMeasure_phasePropagator]
  simp [ω, Real.pi_ne_zero]

end TauCeti.Examples
