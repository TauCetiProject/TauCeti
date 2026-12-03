/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.HalfWave
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Fourier profiles for the wave equation

For Schwartz displacement and velocity, `waveProfilePlus` and `waveProfileMinus` are the
two Fourier-space profiles obtained by applying opposite half-wave phases, with
`sqrtNegLaplacianSymbol ξ = 2π ‖ξ‖`. The identity `waveProfile_norm_sq_add` expresses their
combined squared `L²` norm in terms of the gradient and velocity energies.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, equations (3.12)–(3.14).
-/

public section

noncomputable section

open scoped FourierTransform SchwartzMap
open MeasureTheory FourierTransform

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The positive Fourier profile `e^(itD) (D f̂ + i ĝ)` for Schwartz data, where
`D = sqrtNegLaplacianSymbol`. -/
def waveProfilePlus (f g : 𝓢(E, ℂ)) (t : ℝ) : Lp ℂ 2 (volume : Measure E) :=
  𝓕 (halfWavePropagator ℂ t (𝓕⁻ (((𝓕 f).memLp_sqrtNegLaplacianSymbol_smul volume).toLp _ +
    Complex.I • (𝓕 g).toLp 2 volume)))

/-- The negative Fourier profile `e^(-itD) (D f̂ - i ĝ)` for Schwartz data, where
`D = sqrtNegLaplacianSymbol`. -/
def waveProfileMinus (f g : 𝓢(E, ℂ)) (t : ℝ) : Lp ℂ 2 (volume : Measure E) :=
  𝓕 (halfWavePropagator ℂ (-t) (𝓕⁻ (((𝓕 f).memLp_sqrtNegLaplacianSymbol_smul volume).toLp _ -
    Complex.I • (𝓕 g).toLp 2 volume)))

/-- The positive profile is represented by its pointwise Fourier formula almost everywhere. -/
@[simp]
theorem waveProfilePlus_ae_eq (f g : 𝓢(E, ℂ)) (t : ℝ) :
    waveProfilePlus f g t =ᵐ[volume] fun ξ ↦ phaseSymbol sqrtNegLaplacianSymbol t ξ *
      (2 * (Real.pi : ℂ) * (‖ξ‖ : ℂ) * 𝓕 f ξ + Complex.I * 𝓕 g ξ) := by
  rw [waveProfilePlus]
  set a := ((𝓕 f).memLp_sqrtNegLaplacianSymbol_smul volume).toLp _
  set b := Complex.I • (𝓕 g).toLp 2
  have hphase := coeFn_fourier_phasePropagator sqrtNegLaplacianSymbol t (𝓕⁻ (a + b))
  rw [fourier_fourierInv_eq] at hphase
  filter_upwards [hphase, Lp.coeFn_add a b, Lp.coeFn_smul Complex.I ((𝓕 g).toLp 2),
    ((𝓕 f).memLp_sqrtNegLaplacianSymbol_smul volume).coeFn_toLp, (𝓕 g).coeFn_toLp 2]
    with ξ hp hadd hb ha hg
  have ha' : a ξ = (sqrtNegLaplacianSymbol ξ : ℂ) * 𝓕 f ξ := by
    rw [← Complex.real_smul]
    exact ha
  have hb' : b ξ = Complex.I * 𝓕 g ξ := by
    simpa only [Pi.smul_apply, hg, smul_eq_mul] using hb
  simp only [hp, hadd, Pi.add_apply, ha', hb', smul_eq_mul, sqrtNegLaplacianSymbol_apply,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- The negative profile is represented by its pointwise Fourier formula almost everywhere. -/
@[simp]
theorem waveProfileMinus_ae_eq (f g : 𝓢(E, ℂ)) (t : ℝ) :
    waveProfileMinus f g t =ᵐ[volume] fun ξ ↦ phaseSymbol sqrtNegLaplacianSymbol (-t) ξ *
      (2 * (Real.pi : ℂ) * (‖ξ‖ : ℂ) * 𝓕 f ξ - Complex.I * 𝓕 g ξ) := by
  rw [waveProfileMinus]
  set a := ((𝓕 f).memLp_sqrtNegLaplacianSymbol_smul volume).toLp _
  set b := Complex.I • (𝓕 g).toLp 2
  have hphase := coeFn_fourier_phasePropagator sqrtNegLaplacianSymbol (-t) (𝓕⁻ (a - b))
  rw [fourier_fourierInv_eq] at hphase
  filter_upwards [hphase, Lp.coeFn_sub a b, Lp.coeFn_smul Complex.I ((𝓕 g).toLp 2),
    ((𝓕 f).memLp_sqrtNegLaplacianSymbol_smul volume).coeFn_toLp, (𝓕 g).coeFn_toLp 2]
    with ξ hp hsub hb ha hg
  have ha' : a ξ = (sqrtNegLaplacianSymbol ξ : ℂ) * 𝓕 f ξ := by
    rw [← Complex.real_smul]
    exact ha
  have hb' : b ξ = Complex.I * 𝓕 g ξ := by
    simpa only [Pi.smul_apply, hg, smul_eq_mul] using hb
  simp only [hp, hsub, Pi.sub_apply, ha', hb', smul_eq_mul, sqrtNegLaplacianSymbol_apply,
    Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- The sum of the squared profile norms is twice the sum of the gradient energy (written in
Fourier variables) and the squared `L²` velocity norm. -/
theorem waveProfile_norm_sq_add (f g : 𝓢(E, ℂ)) (t : ℝ) :
    ‖waveProfilePlus f g t‖ ^ 2 + ‖waveProfileMinus f g t‖ ^ 2 =
      2 * ((∫ ξ, sqrtNegLaplacianSymbol ξ ^ 2 * ‖𝓕 f ξ‖ ^ 2) + ‖g.toLp 2‖ ^ 2) := by
  set a := ((𝓕 f).memLp_sqrtNegLaplacianSymbol_smul volume).toLp _ with hA
  set b := Complex.I • (𝓕 g).toLp 2 with hB
  have ha : ‖a‖ ^ 2 = ∫ ξ, sqrtNegLaplacianSymbol ξ ^ 2 * ‖𝓕 f ξ‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, hA]
    refine integral_congr_ae (((𝓕 f).memLp_sqrtNegLaplacianSymbol_smul volume).coeFn_toLp.mono ?_)
    intro ξ hξ
    simp only [hξ, norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
  have hg : ‖(𝓕 g).toLp 2‖ = ‖g.toLp 2‖ := by
    rw [← SchwartzMap.toLp_fourier_eq, Lp.norm_fourier_eq]
  have hb : ‖b‖ = ‖g.toLp 2‖ := by
    rw [hB, norm_smul, Complex.norm_I, one_mul, hg]
  have hplus : ‖waveProfilePlus f g t‖ = ‖a + b‖ := by
    rw [waveProfilePlus, Lp.norm_fourier_eq (E := E), norm_phasePropagator_apply]
    rw [← Lp.norm_fourier_eq (𝓕⁻ (a + b)), fourier_fourierInv_eq]
  have hminus : ‖waveProfileMinus f g t‖ = ‖a - b‖ := by
    rw [waveProfileMinus, Lp.norm_fourier_eq (E := E), norm_phasePropagator_apply]
    rw [← Lp.norm_fourier_eq (𝓕⁻ (a - b)), fourier_fourierInv_eq]
  rw [hplus, hminus, parallelogram_law_with_norm ℂ, ha, hb]

end TauCeti
