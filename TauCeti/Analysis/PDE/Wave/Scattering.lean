/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.HalfWave
import TauCeti.Analysis.Sobolev.Homogeneous
import TauCeti.Analysis.Sobolev.WeakDeriv.TemperedDistribution

/-!
# Fourier profiles for the wave equation

The sign-parameterized `waveProfile` takes the `L²` Fourier data `D f̂` and `ĝ`, where
`sqrtNegLaplacianSymbol ξ = 2π ‖ξ‖` is the symbol of `D`. The identity
`norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq` gives the combined squared norm of the
two profiles. Its Schwartz specialization uses `SchwartzMap.norm_sqrtNegLaplacianFourierToLp_sq`
to identify the displacement term with gradient energy via the homogeneous Sobolev norm.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, equations (3.12)–(3.14).
-/

public section

noncomputable section

open scoped FourierTransform SchwartzMap LineDeriv TemperedDistribution
open MeasureTheory FourierTransform

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Fourier profile with phase parameter `s` for weighted displacement `a = D f̂` and
Fourier-transformed velocity `b = ĝ` in `L²`. The two wave profiles use `s = 1` and `s = -1`. -/
def waveProfile (s t : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) : Lp ℂ 2 (volume : Measure E) :=
  𝓕 (halfWavePropagator ℂ (s * t) (𝓕⁻ (a + ((s : ℂ) * Complex.I) • b)))

/-- The wave profile is the Fourier conjugate of the half-wave propagator applied to the
signed combination of the Fourier data. -/
theorem waveProfile_def (s t : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) :
    waveProfile s t a b = 𝓕 (halfWavePropagator ℂ (s * t) (𝓕⁻ (a + ((s : ℂ) * Complex.I) • b))) :=
  (rfl)

/-- At time zero, the profile is the signed combination of the Fourier data. -/
@[simp]
theorem waveProfile_time_zero (s : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) :
    waveProfile s 0 a b = a + ((s : ℂ) * Complex.I) • b := by
  -- The phase is the identity at time zero, leaving only Fourier inversion.
  rw [waveProfile_def, mul_zero, halfWavePropagator_def, phasePropagator_zero,
    ContinuousLinearMap.id_apply, fourier_fourierInv_eq]

/-- The profile is represented by its pointwise Fourier formula almost everywhere. -/
theorem coeFn_waveProfile (s t : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) :
    waveProfile s t a b =ᵐ[volume] fun ξ ↦
      phaseSymbol sqrtNegLaplacianSymbol (s * t) ξ * (a ξ + (s : ℂ) * Complex.I * b ξ) := by
  rw [waveProfile_def]
  set c := (s : ℂ) * Complex.I
  have hp := coeFn_fourier_phasePropagator sqrtNegLaplacianSymbol (s * t) (𝓕⁻ (a + c • b))
  rw [fourier_fourierInv_eq] at hp
  filter_upwards [hp, Lp.coeFn_add a (c • b), Lp.coeFn_smul c b] with ξ hphase hadd hsmul
  simp only [hphase, hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]

/-- For Schwartz data, the profile weights the displacement Fourier transform by
`sqrtNegLaplacianSymbol` and combines it with the velocity Fourier transform. -/
theorem coeFn_waveProfile_schwartz (s t : ℝ) (f g : 𝓢(E, ℂ)) :
    waveProfile s t f.sqrtNegLaplacianFourierToLp ((𝓕 g).toLp 2) =ᵐ[volume] fun ξ ↦
      phaseSymbol sqrtNegLaplacianSymbol (s * t) ξ *
        ((sqrtNegLaplacianSymbol ξ : ℂ) * 𝓕 f ξ + (s : ℂ) * Complex.I * 𝓕 g ξ) := by
  filter_upwards [coeFn_waveProfile s t f.sqrtNegLaplacianFourierToLp ((𝓕 g).toLp 2),
    f.coeFn_sqrtNegLaplacianFourierToLp, (𝓕 g).coeFn_toLp 2] with ξ hp hf hg
  rw [hp, hf, hg, Complex.real_smul]

/-- The half-wave phase preserves the norm of the signed combination of the Fourier data. -/
@[simp]
theorem norm_waveProfile (s t : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) :
    ‖waveProfile s t a b‖ = ‖a + ((s : ℂ) * Complex.I) • b‖ := by
  rw [waveProfile_def, Lp.norm_fourier_eq (E := E), norm_phasePropagator_apply,
    ← Lp.norm_fourier_eq (𝓕⁻ (a + ((s : ℂ) * Complex.I) • b)), fourier_fourierInv_eq]

/-- The two wave profiles have combined squared norm twice the squared energy-data norm. -/
theorem norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq
    (t : ℝ) (a b : Lp ℂ 2 (volume : Measure E)) :
    ‖waveProfile 1 t a b‖ ^ 2 + ‖waveProfile (-1) t a b‖ ^ 2 = 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have hI : ‖Complex.I • b‖ = ‖b‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  simp only [norm_waveProfile, Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_mul,
    neg_smul, ← sub_eq_add_neg, parallelogram_law_with_norm ℂ, hI]

/-- For Schwartz displacement, the squared `L²` norm of `D f̂` is the sum of the squared
`L²` norms of the directional derivatives along any orthonormal basis. -/
theorem _root_.SchwartzMap.norm_sqrtNegLaplacianFourierToLp_sq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {ι : Type*} [Fintype ι] (f : 𝓢(E, F))
    (e : OrthonormalBasis ι ℝ E) :
    ‖f.sqrtNegLaplacianFourierToLp‖ ^ 2 =
      ∑ i, ‖(∂_{e i} f).toLp 2‖ ^ 2 := by
  have hnorm : ‖f.sqrtNegLaplacianFourierToLp‖ₑ =
      Lp.eHomogeneousSobolevNorm (f.toLp 2) 1 := by
    rw [Lp.eNorm_def, Lp.eHomogeneousSobolevNorm_def, f.toLp_fourier_eq]
    refine eLpNorm_congr_ae ?_
    filter_upwards [f.coeFn_sqrtNegLaplacianFourierToLp, (𝓕 f).coeFn_toLp 2] with ξ hξ hF
    rw [hξ, hF, Real.rpow_one, sqrtNegLaplacianSymbol_apply]
  let d (i : ι) : Lp F 2 (volume : Measure E) := (∂_{e i} f).toLp 2
  have hd (i : ι) : ∂_{e i} ((f.toLp 2 : Lp F 2 (volume : Measure E)) :
      𝓢'(E, F)) = d i :=
    lineDerivOp_toTemperedDistribution_eq_of_contDiff (f.smooth 1)
      (f.coeFn_toLp 2) ((∂_{e i} f).coeFn_toLp 2)
  have hs : Lp.eHomogeneousSobolevNorm (f.toLp 2) 1 ^ 2 = ∑ i, ‖d i‖ₑ ^ 2 := by
    apply Lp.eHomogeneousSobolevNorm_one_sq e
    exact hd
  rw [← hnorm] at hs
  have hreal := congrArg ENNReal.toReal hs
  rw [ENNReal.toReal_pow, toReal_eNorm,
    ENNReal.toReal_sum (fun i _ ↦ ENNReal.pow_ne_top (eNorm_ne_top (x := d i)))] at hreal
  simpa only [ENNReal.toReal_pow, toReal_eNorm] using hreal

/-- For Schwartz displacement and velocity, the combined squared profile norm is twice the sum
of the squared gradient norm (summed over an orthonormal basis) and squared velocity norm. -/
theorem norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq_schwartz
    {ι : Type*} [Fintype ι] (f g : 𝓢(E, ℂ)) (e : OrthonormalBasis ι ℝ E) (t : ℝ) :
    ‖waveProfile 1 t f.sqrtNegLaplacianFourierToLp ((𝓕 g).toLp 2)‖ ^ 2 +
    ‖waveProfile (-1) t f.sqrtNegLaplacianFourierToLp ((𝓕 g).toLp 2)‖ ^ 2 =
      2 * ((∑ i, ‖(∂_{e i} f).toLp 2‖ ^ 2) + ‖g.toLp 2‖ ^ 2) := by
  rw [norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq, SchwartzMap.norm_fourier_toL2_eq,
    f.norm_sqrtNegLaplacianFourierToLp_sq e]

end TauCeti
