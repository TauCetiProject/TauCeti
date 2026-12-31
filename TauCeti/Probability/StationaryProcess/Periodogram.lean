/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StationaryProcess.Spectral.Measure
public import TauCeti.NumberTheory.LSeries.HigherPole.SquaredSinc
import TauCeti.Analysis.Fourier.Multiplier.Measure
import TauCeti.Analysis.SpecialFunctions.Integrability.Hat
import TauCeti.Analysis.SpecialFunctions.Integrals.FourierCharacter.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Lp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# The periodogram of a stationary family

For an observation window of length `T > 0`, `TauCeti.periodogram X T ξ` is the squared norm
of the finite Fourier integral at frequency `ξ`, divided by `T`. For random variables in `L²`
this is the expected periodogram. See G. Lindgren, *Lectures on Stationary Stochastic Processes*,
Lund University, 2006, proof of Theorem 4:3, pp. 83–86, in angular frequency.

For an interval integrable family in `L²(P; E)` whose representatives are jointly almost everywhere
strongly measurable, the periodogram is the expectation of the periodograms of the sample functions
(`IntervalIntegrable.periodogram_eq_integral_periodogram`).

For a stationary family in a Hilbert space, continuous at zero, we give three formulas for the
power in the window:

* `TauCeti.IsInnerStationary.norm_intervalIntegral_exp_smul_sq_eq_integral_autocov` expresses
  it as a double integral in time, useful for passing to the lag variable.
* `TauCeti.IsInnerStationary.periodogram_eq_integral_squaredSinc` expresses the periodogram
  as the spectral measure smoothed by the Fejér kernel `T sinc(π T x)²`. This kernel has unit
  mass and concentrates at zero as `T → ∞`, even when the spectrum has atoms.
* `TauCeti.IsInnerStationary.periodogram_eq_fourier` expresses the periodogram as the Fourier
  transform of the autocovariance damped by the triangle `max 0 (1 - |τ| / T)`, which is the
  fraction of the window available at lag `τ`.

As a function of the frequency the periodogram is integrable, and integrating it against an
essentially bounded function averages that function over the Fejér kernel and then over the spectral
measure (`TauCeti.IsInnerStationary.integral_periodogram_smul`). In particular its total mass is the
power `‖X 0‖²` of the family, for every window of positive length
(`TauCeti.IsInnerStationary.integral_periodogram`).

The first two formulas follow from identities for arbitrary integrable weights, with the time
measure restricted to the observation window. The frequency formula uses
`TauCeti.IsInnerStationary.spectralIsometry` to integrate plane waves
in `L²` of the spectral measure. `MeasureTheory.Integrable.coeFn_integral_Lp` gives a pointwise
representative of this integral, as needed for time averages at individual frequencies.
`Real.integral_exp_two_mul_mul_I_eq_exp_mul_sinc` evaluates the scalar integral after rescaling
the window to unit length.
-/

public section

noncomputable section

open Complex MeasureTheory Real
open scoped ComplexConjugate FourierTransform InnerProductSpace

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

/-- In an incomplete space the periodogram is zero, since the Bochner integral is. -/
theorem periodogram_eq_zero_of_not_completeSpace (hE : ¬CompleteSpace E) (X : ℝ → E) (T ξ : ℝ) :
    periodogram X T ξ = 0 := by
  simp [periodogram_def, _root_.intervalIntegral.integral_of_not_completeSpace hE]

/-- The periodogram is nonnegative for nonnegative observation times. -/
theorem periodogram_nonneg (X : ℝ → E) {T : ℝ} (hT : 0 ≤ T) (ξ : ℝ) :
    0 ≤ periodogram X T ξ := by
  rw [periodogram_def]
  positivity

/-- **The periodogram in `L²` is the expected periodogram.** Let `X t`, for `t` between `0` and `T`,
be an integrable family in `L²(P; E)` represented by a process `Y` for which `(t, ω) ↦ Y t ω` is
almost everywhere strongly measurable on the product space. The periodogram of `X` is the
expectation of the periodogram of the sample functions `t ↦ Y t ω`. -/
theorem _root_.IntervalIntegrable.periodogram_eq_integral_periodogram {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [SFinite P] [CompleteSpace E] {X : ℝ → Lp E 2 P}
    {Y : ℝ → Ω → E} {T : ℝ} (hX : IntervalIntegrable X volume 0 T)
    (hY : AEStronglyMeasurable (Function.uncurry Y)
      ((volume.restrict (Set.uIoc 0 T)).prod P))
    (heq : ∀ᵐ t ∂volume.restrict (Set.uIoc 0 T), X t =ᵐ[P] Y t) (ξ : ℝ) :
    periodogram X T ξ = ∫ ω, periodogram (fun t ↦ Y t ω) T ξ ∂P := by
  have he : Continuous fun t : ℝ ↦ cexp (-(2 * π * ξ * t * I)) := by fun_prop
  have hi : Integrable (fun t : ℝ ↦ cexp (-(2 * π * ξ * t * I)) • X t)
      (volume.restrict (Set.uIoc 0 T)) :=
    intervalIntegrable_iff.1 (hX.continuousOn_smul he.continuousOn)
  have hrep := hi.coeFn_integral_Lp (X := fun (t : ℝ) ω ↦ cexp (-(2 * π * ξ * t * I)) • Y t ω)
    (he.aestronglyMeasurable.comp_fst.smul hY) <| by
      filter_upwards [heq] with t ht
      exact Lp.coeFn_smul_ae_eq_of_ae_eq (cexp (-(2 * π * ξ * t * I))) ht
  simp only [periodogram_def, integral_div, intervalIntegral.norm_intervalIntegral_eq]
  -- The two real scalar actions on `Lp E 2 P`, by restriction from `ℂ` and by the pointwise real
  -- action, agree by instance unfolding.
  exact congrArg (· / T) (Lp.norm_sq_eq_integral_of_ae_eq hrep)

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

/-! ### The periodogram as a function of the frequency -/

/-- The periodogram is an integrable function of the frequency. -/
theorem integrable_periodogram (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) (T : ℝ) :
    Integrable (periodogram X T) := by
  rw [funext (hX.periodogram_eq_integral_squaredSinc hc T)]
  exact (integrable_squaredSinc_sub_prod _ _).integral_prod_left

/-- **Testing the periodogram.** The integral of an essentially bounded `g` against the periodogram
is the integral against the spectral measure of the averages of `g` over the Fejér kernel. -/
theorem integral_periodogram_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) (T : ℝ) {g : ℝ → F} {M : ℝ}
    (hg : AEStronglyMeasurable g) (hM : ∀ᵐ ξ, ‖g ξ‖ ≤ M) :
    ∫ ξ, periodogram X T ξ • g ξ =
      ∫ η, (∫ v, squaredSinc (π * T) v • g (η - v)) ∂spectralMeasure X := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF]
  simp_rw [hX.periodogram_eq_integral_squaredSinc hc, ← integral_smul_const]
  rw [integral_integral_swap]
  · refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
    dsimp only
    rw [← integral_sub_left_eq_self (fun ξ ↦ squaredSinc (π * T) (η - ξ) • g ξ) volume η]
    simp only [sub_sub_cancel]
  · exact (integrable_squaredSinc_sub_prod _ _).smul_bdd M hg.comp_fst (ae_of_ae_fst hM)

/-- For every window of positive length, the integral of the periodogram over all frequencies is
the power `‖X 0‖ ^ 2` of the family. -/
theorem integral_periodogram (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) {T : ℝ}
    (hT : 0 < T) : ∫ ξ, periodogram X T ξ = ‖X 0‖ ^ 2 := by
  have h := hX.integral_periodogram_smul hc T (g := fun _ ↦ (1 : ℝ)) (M := 1)
    aestronglyMeasurable_const (by simp)
  simpa [squaredSinc_mass (mul_pos pi_pos hT), hX.spectralMeasure_real_univ hc] using h

/-- **The periodogram in the lag variable.** For an observation window of length `T > 0` the
periodogram is the Fourier transform of the autocovariance multiplied by the triangle
`max 0 (1 - |τ| / T)`. -/
theorem periodogram_eq_fourier (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) {T : ℝ}
    (hT : 0 < T) (ξ : ℝ) :
    (periodogram X T ξ : ℂ) =
      𝓕 (fun τ : ℝ ↦ ((max 0 (1 - |τ| / T) : ℝ) : ℂ) * autocov X τ) ξ := by
  set w : ℝ → ℂ := fun τ ↦ ((max 0 (1 - |τ| / T) : ℝ) : ℂ)
  have hwi : Integrable w := (integrable_max_zero_one_sub_abs_div hT).ofReal
  -- The Fejér kernel is the inverse Fourier transform of the triangle.
  have hK (x : ℝ) : (squaredSinc (π * T) x : ℂ) = 𝓕⁻ w x := by
    have hscale : squaredSinc (π * T) x = 2 * π * squaredSinc (T / 2) (2 * π * -x) := by
      rw [mul_neg, squaredSinc_neg_right, ← squaredSinc_mul_left,
        show 2 * π * (T / 2) = π * T by ring]
    have h := fourier_triangle (ell := T / 2) (by positivity) (-x)
    rw [mul_div_cancel₀ T two_ne_zero, ← hscale] at h
    rw [Real.fourierInv_eq_fourier_neg, h]
  -- Averaging the translates of `𝓕⁻ w` over the spectral measure multiplies `w` by the
  -- autocovariance.
  have hw : (fun τ : ℝ ↦ charFun (spectralMeasure X) ((2 * π) • τ) • w τ) =
      fun τ ↦ w τ * autocov X τ := by
    funext τ
    rw [smul_eq_mul, smul_eq_mul, hX.charFun_spectralMeasure hc, mul_comm]
  have h := hwi.integral_fourierInv_add_eq (spectralMeasure X) (-ξ)
  rw [hw, Real.fourierInv_eq_fourier_neg, neg_neg] at h
  rw [hX.periodogram_eq_integral_squaredSinc hc, ← integral_complex_ofReal]
  simp_rw [hK, sub_eq_neg_add _ ξ]
  exact h

end IsInnerStationary

end TauCeti
