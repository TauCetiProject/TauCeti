/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StationaryProcess.SpectralMeasure
public import TauCeti.NumberTheory.LSeries.HigherPole.SquaredSinc
import TauCeti.Analysis.Fourier.PeriodicSinc
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Lp

/-!
# The periodogram of a stationary family

For an observation window of length `T > 0`, `TauCeti.periodogram X T ξ` is the squared norm
of the finite Fourier integral at frequency `ξ`, divided by `T`. For random variables in `L²`
this is the expected periodogram. See G. Lindgren, *Lectures on Stationary Stochastic Processes*,
Lund University, 2006, proof of Theorem 4:3, pp. 83–86, in angular frequency.

For a stationary family in a Hilbert space, continuous at zero, we give two formulas for the
power in the window:

* `TauCeti.IsInnerStationary.norm_intervalIntegral_exp_smul_sq_eq_integral_autocov` expresses
  it as a double integral in time, useful for passing to the lag variable.
* `TauCeti.IsInnerStationary.periodogram_eq_integral_squaredSinc` expresses the periodogram
  as the spectral measure smoothed by the Fejér kernel `T sinc(π T x)²`. This kernel has unit
  mass and concentrates at zero as `T → ∞`, even when the spectrum has atoms.

Both formulas follow from identities for arbitrary integrable weights, with the time measure
restricted to the observation window. The frequency formula uses
`TauCeti.IsInnerStationary.spectralIsometry` to integrate plane waves
in `L²` of the spectral measure. `MeasureTheory.Integrable.coeFn_integral_Lp` gives a pointwise
representative of this integral, as needed for time averages at individual frequencies.
`Real.integral_exp_two_mul_mul_I_eq_exp_mul_sinc` evaluates the scalar integral after rescaling
the window to unit length.
-/

public section

noncomputable section

open Complex MeasureTheory Real
open scoped ComplexConjugate InnerProductSpace

namespace TauCeti

open HigherPoleTauberian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- The **periodogram** of `X` over `0..T` at ordinary frequency `ξ`. At `T = 0` it is zero.
As with the Bochner integral, it is zero if `E` is incomplete. -/
def periodogram (X : ℝ → E) (T ξ : ℝ) : ℝ :=
  ‖∫ t in (0 : ℝ)..T, cexp (-(2 * π * ξ * t * I)) • X t‖ ^ 2 / T

theorem periodogram_def (X : ℝ → E) (T ξ : ℝ) :
    periodogram X T ξ = ‖∫ t in (0 : ℝ)..T, cexp (-(2 * π * ξ * t * I)) • X t‖ ^ 2 / T :=
  (rfl)

@[simp] theorem periodogram_zero (X : ℝ → E) (ξ : ℝ) : periodogram X 0 ξ = 0 := by
  simp [periodogram_def]

/-- The periodogram is nonnegative for nonnegative observation times. -/
theorem periodogram_nonneg (X : ℝ → E) {T : ℝ} (hT : 0 ≤ T) (ξ : ℝ) :
    0 ≤ periodogram X T ξ := by
  rw [periodogram_def]
  positivity

namespace IsInnerStationary

variable [CompleteSpace E] {μ : Measure ℝ} {g : ℝ → ℂ}

/-- The power of a weighted integral of a stationary family is a double integral of its
autocovariance, with the weight conjugated in the first inner product argument. -/
theorem norm_integral_smul_sq_eq_integral_autocov (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (hg : Integrable g μ) :
    (‖∫ t, g t • X t ∂μ‖ : ℂ) ^ 2 =
      ∫ t, ∫ s, conj (g s) * g t * autocov X (t - s) ∂μ ∂μ := by
  have hf : Integrable (fun t ↦ g t • X t) μ :=
    hg.smul_bdd ‖X 0‖ (hX.continuous_of_continuousAt_zero hc).aestronglyMeasurable
      (ae_of_all _ fun t ↦ (hX.norm_apply_eq t).le)
  calc
    _ = ⟪∫ s, g s • X s ∂μ, ∫ t, g t • X t ∂μ⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    _ = _ := by
      rw [← integral_inner hf]
      simp_rw [← integral_inner_left hf, inner_smul_left, inner_smul_right,
        hX.inner_eq_autocov, mul_assoc]

/-- The spectral representative of a weighted integral is obtained by integrating the plane
waves against the same weight. -/
theorem exists_spectralIsometry_eq_integral_smul [SFinite μ] (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (hg : Integrable g μ) :
    ∃ f : Lp ℂ 2 (spectralMeasure X),
      hX.spectralIsometry hc f = ∫ t, g t • X t ∂μ ∧
      ⇑f =ᵐ[spectralMeasure X] fun η ↦ ∫ t, g t * cexp (2 * π * η * t * I) ∂μ := by
  let e (t : ℝ) := (spectralMeasure X).expLp (2 * π * t)
  have he : Continuous e := by
    rw [(hX.spectralIsometry hc).isometry.isUniformInducing.isInducing.continuous_iff]
    simpa only [Function.comp_def, e, hX.spectralIsometry_expLp hc] using
      hX.continuous_of_continuousAt_zero hc
  have hf : Integrable (fun t ↦ g t • e t) μ :=
    hg.smul_bdd ‖e 0‖ he.aestronglyMeasurable (ae_of_all _ fun t ↦
      ((spectralMeasure X).isInnerStationary_expLp.norm_apply_eq t).le)
  refine ⟨∫ t, g t • e t ∂μ, ?_, ?_⟩
  · simp only [← LinearIsometry.integral_comp_comm, map_smul, e, hX.spectralIsometry_expLp hc]
  refine hf.coeFn_integral_Lp (X := fun t η : ℝ ↦ g t * cexp (2 * π * η * t * I)) ?_
    (ae_of_all _ fun t ↦ ?_)
  · have hcont : Continuous fun z : ℝ × ℝ ↦ cexp (2 * π * z.2 * z.1 * I) := by fun_prop
    exact hg.aestronglyMeasurable.comp_fst.mul hcont.aestronglyMeasurable
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [(spectralMeasure X).coeFn_expLp (2 * π * t)] with η hη
  simp only [Pi.smul_apply, e, hη, smul_eq_mul, Real.inner_apply]
  congr 2
  push_cast
  ring

/-- The power of a weighted integral is the integral of the squared modulus of the frequency
response against the spectral measure. -/
theorem norm_integral_smul_sq_eq_integral_spectralMeasure [SFinite μ] (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (hg : Integrable g μ) :
    ‖∫ t, g t • X t ∂μ‖ ^ 2 =
      ∫ η, ‖∫ t, g t * cexp (2 * π * η * t * I) ∂μ‖ ^ 2 ∂spectralMeasure X := by
  obtain ⟨f, hf, hrep⟩ := hX.exists_spectralIsometry_eq_integral_smul hc hg
  rw [← hf, LinearIsometry.norm_map, Lp.norm_sq_eq_integral_of_ae_eq hrep]

/-- The squared norm of the finite Fourier integral as a double integral of the autocovariance
against the Fourier phase at lag `t - s`. -/
theorem norm_intervalIntegral_exp_smul_sq_eq_integral_autocov (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (T ξ : ℝ) :
    (‖∫ t in (0 : ℝ)..T, cexp (-(2 * π * ξ * t * I)) • X t‖ : ℂ) ^ 2 =
      ∫ t in (0 : ℝ)..T, ∫ s in (0 : ℝ)..T,
        cexp (2 * π * ξ * (s - t) * I) * autocov X (t - s) := by
  have hg : IntegrableOn (fun t : ℝ ↦ cexp (-(2 * π * ξ * t * I))) (Set.uIoc 0 T) :=
    Continuous.integrableOn_uIoc (by fun_prop)
  rw [intervalIntegral.norm_intervalIntegral_eq, hX.norm_integral_smul_sq_eq_integral_autocov hc hg]
  have hphase (s t : ℝ) : conj (cexp (-(2 * π * ξ * s * I))) * cexp (-(2 * π * ξ * t * I)) =
      cexp (2 * π * ξ * (s - t) * I) := by
    simp only [← Complex.exp_conj, map_neg, map_mul, map_ofNat, conj_ofReal, conj_I,
      ← Complex.exp_add]
    congr 1
    ring
  simp only [hphase, intervalIntegral.intervalIntegral_eq_integral_uIoc]
  split_ifs <;> simp only [one_smul, neg_one_smul, integral_neg, neg_neg]

private theorem window_phase (ξ η t : ℝ) :
    cexp (-(2 * π * ξ * t * I)) * cexp (2 * π * η * t * I) =
      cexp (2 * π * (η - ξ) * t * I) := by
  rw [← Complex.exp_add]
  congr 1
  ring

/-- The finite Fourier integral is the spectral image of the scalar window integral at the
frequency difference `η - ξ`. In particular, division by `T` gives the spectral representative
of the modulated time average. -/
theorem exists_spectralIsometry_eq_intervalIntegral_exp_smul (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (T ξ : ℝ) :
    ∃ f : Lp ℂ 2 (spectralMeasure X),
      hX.spectralIsometry hc f = ∫ t in (0 : ℝ)..T, cexp (-(2 * π * ξ * t * I)) • X t ∧
      ⇑f =ᵐ[spectralMeasure X] fun η ↦
        ∫ t in (0 : ℝ)..T, cexp (2 * π * (η - ξ) * t * I) := by
  have hg : IntegrableOn (fun t : ℝ ↦ cexp (-(2 * π * ξ * t * I))) (Set.uIoc 0 T) :=
    Continuous.integrableOn_uIoc (by fun_prop)
  obtain ⟨f, hf, hrep⟩ := hX.exists_spectralIsometry_eq_integral_smul hc hg
  simp only [window_phase] at hrep
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  split_ifs
  · simp only [one_smul]
    exact ⟨f, hf, hrep⟩
  · simp only [neg_one_smul]
    exact ⟨-f, by rw [map_neg, hf], (Lp.coeFn_neg _).trans hrep.neg⟩

/-- The power in a finite Fourier integral is the integral of the squared scalar window
response against the spectral measure. -/
theorem norm_intervalIntegral_exp_smul_sq_eq_integral_spectralMeasure (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (T ξ : ℝ) :
    ‖∫ t in (0 : ℝ)..T, cexp (-(2 * π * ξ * t * I)) • X t‖ ^ 2 =
      ∫ η, ‖∫ t in (0 : ℝ)..T, cexp (2 * π * (η - ξ) * t * I)‖ ^ 2 ∂spectralMeasure X := by
  have hg : IntegrableOn (fun t : ℝ ↦ cexp (-(2 * π * ξ * t * I))) (Set.uIoc 0 T) :=
    Continuous.integrableOn_uIoc (by fun_prop)
  simpa only [intervalIntegral.norm_intervalIntegral_eq, window_phase] using
    hX.norm_integral_smul_sq_eq_integral_spectralMeasure hc hg

/-- **Fejér formula for the periodogram.** Each frequency `η` contributes a translate of
`T sinc(π T x)²`, with value `T` at `ξ = η`. The formula also holds for oriented windows. -/
theorem periodogram_eq_integral_squaredSinc (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (T ξ : ℝ) :
    periodogram X T ξ = ∫ η, squaredSinc (π * T) (η - ξ) ∂spectralMeasure X := by
  rw [periodogram_def, hX.norm_intervalIntegral_exp_smul_sq_eq_integral_spectralMeasure hc,
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t : ℝ ↦ cexp (2 * π * (η - ξ) * t * I)) T
  have hphase (x : ℝ) : 2 * (π : ℂ) * (η - ξ) * ↑(T * x) * I =
      2 * ↑(π * T * (η - ξ)) * I * x := by push_cast; ring
  simp only [mul_zero, mul_one, hphase, Real.integral_exp_two_mul_mul_I_eq_exp_mul_sinc] at h
  dsimp only
  simp only [← h, norm_smul, norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, squaredSinc_def, mul_div_cancel_left₀ _ pi_ne_zero]
  by_cases hT : T = 0
  · simp [hT]
  field_simp

end IsInnerStationary

end TauCeti
