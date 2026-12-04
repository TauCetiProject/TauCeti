/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.HalfWave
public import TauCeti.Analysis.PDE.Wave.Propagator
public import TauCeti.Analysis.Sobolev.Homogeneous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier profiles for the wave equation

The sign-parameterized `waveProfile` takes the `L²` Fourier data `D f̂` and `ĝ`, where
`sqrtNegLaplacianSymbol ξ = 2π ‖ξ‖` is the symbol of `D`. The identity
`norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq` gives the combined squared norm of the
two profiles. Its Schwartz specialization uses `SchwartzMap.norm_sqrtNegLaplacianFourierToLp_sq`
to identify the displacement term with gradient energy via the homogeneous Sobolev norm.

## Data of finite energy and free waves

For a position `f ∈ L²(E, F)`, the weighted Fourier transform `ξ ↦ 2π ‖ξ‖ 𝓕 f(ξ)` is square
integrable exactly when `|f|_{\dot H^1} = ‖∇f‖₂` is finite
(`TauCeti.memLp_sqrtNegLaplacianSymbol_smul_fourier_iff`), and then its `L²` norm is
`|f|_{\dot H^1}` (`TauCeti.eNorm_eq_eHomogeneousSobolevNorm_of_ae_eq`). For such `f` and any
velocity `g ∈ L²`:

* the squared `L²` norms of the two profiles add up to `2 (‖∇f‖₂² + ‖g‖₂²)`
  (`TauCeti.norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq_of_ae_eq`);
* the free wave `u(t) = cos(tD) f + D⁻¹ sin(tD) g` is differentiable in `L²`
  (`TauCeti.differentiable_waveCosPropagator_apply`), its velocity has Fourier transform
  `-2π ‖ξ‖ sin(2π t ‖ξ‖) 𝓕 f + cos(2π t ‖ξ‖) 𝓕 g`
  (`TauCeti.coeFn_fourier_of_hasDerivAt_waveCosPropagator_add_waveSinPropagator`), and both
  profiles of `(u(t), ∂ₜu(t))` are independent of `t`
  (`TauCeti.waveProfile_one_eq_of_hasDerivAt`, `TauCeti.waveProfile_neg_one_eq_of_hasDerivAt`).

## Scattering

A curve of Fourier data `(a(t), b(t))`, with `a(t) = D û(t)` and `b(t) = 𝓕 v(t)` for a position
`u(t)` and a velocity `v(t)`, **scatters** in `\dot H^1 × L²` as `t → ∞` when both of its profiles
converge in `L²` (`TauCeti.WaveScattersAtTop`). Free waves with data in `\dot H^1 × L²` scatter
(`TauCeti.waveScattersAtTop_waveCosPropagator_add_waveSinPropagator`), and so does every curve
whose distance in `L² × L²` to a scattering curve tends to `0`
(`TauCeti.WaveScattersAtTop.of_tendsto_sub`), since the profiles are Lipschitz in the data
(`TauCeti.norm_waveProfile_sub_waveProfile_le`).

The free wave has Fourier transform `cos(tω) 𝓕 f + ω⁻¹ sin(tω) 𝓕 g` and velocity
`-ω sin(tω) 𝓕 f + cos(tω) 𝓕 g`, so `ω 𝓕 u(t) + i 𝓕 ∂ₜu(t) = exp(-itω) (ω 𝓕 f + i 𝓕 g)`. The
velocity exists in `L²` when `ω 𝓕 f` is square integrable: the difference quotients of `cos(tω)`
are bounded by `ω`, so dominated convergence on the Fourier side applies
(`MeasureTheory.Lp.hasDerivAt_fourierMultiplierCLM_toLp_apply`).

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006, equations (3.12)–(3.14).
-/

public section

noncomputable section

open scoped FourierTransform SchwartzMap LineDeriv ENNReal Topology
open MeasureTheory FourierTransform Filter Complex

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
    waveProfile s t (SchwartzMap.sqrtNegLaplacianFourierToLp f) ((𝓕 g).toLp 2) =ᵐ[volume] fun ξ ↦
      phaseSymbol sqrtNegLaplacianSymbol (s * t) ξ *
        ((sqrtNegLaplacianSymbol ξ : ℂ) * 𝓕 f ξ + (s : ℂ) * Complex.I * 𝓕 g ξ) := by
  filter_upwards [coeFn_waveProfile s t (SchwartzMap.sqrtNegLaplacianFourierToLp f) ((𝓕 g).toLp 2),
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

/-- For Schwartz displacement and velocity, the combined squared profile norm is twice the sum
of the squared gradient norm (summed over an orthonormal basis) and squared velocity norm. -/
theorem norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq_schwartz
    {ι : Type*} [Fintype ι] (f g : 𝓢(E, ℂ)) (e : OrthonormalBasis ι ℝ E) (t : ℝ) :
    ‖waveProfile 1 t (SchwartzMap.sqrtNegLaplacianFourierToLp f) ((𝓕 g).toLp 2)‖ ^ 2 +
    ‖waveProfile (-1) t (SchwartzMap.sqrtNegLaplacianFourierToLp f) ((𝓕 g).toLp 2)‖ ^ 2 =
      2 * ((∑ i, ‖(∂_{e i} f).toLp 2‖ ^ 2) + ‖g.toLp 2‖ ^ 2) := by
  rw [norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq, SchwartzMap.norm_fourier_toL2_eq,
    f.norm_sqrtNegLaplacianFourierToLp_sq e]


/-! ### Profiles of energy-class data -/

/-- The profiles are linear in the data: the profile of a difference is the difference of the
profiles. -/
theorem waveProfile_sub (s t : ℝ) (a₁ a₂ b₁ b₂ : Lp ℂ 2 (volume : Measure E)) :
    waveProfile s t (a₁ - a₂) (b₁ - b₂) = waveProfile s t a₁ b₁ - waveProfile s t a₂ b₂ := by
  have h : a₁ - a₂ + ((s : ℂ) * I) • (b₁ - b₂) =
      (a₁ + ((s : ℂ) * I) • b₁) - (a₂ + ((s : ℂ) * I) • b₂) := by
    rw [smul_sub]
    abel
  rw [waveProfile_def, waveProfile_def, waveProfile_def, h, fourierInv_sub, map_sub, fourier_sub]

/-- **The profiles are Lipschitz in the data.** -/
theorem norm_waveProfile_sub_waveProfile_le (s t : ℝ) (a₁ a₂ b₁ b₂ : Lp ℂ 2 (volume : Measure E)) :
    ‖waveProfile s t a₁ b₁ - waveProfile s t a₂ b₂‖ ≤ ‖a₁ - a₂‖ + |s| * ‖b₁ - b₂‖ := by
  rw [← waveProfile_sub, norm_waveProfile]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_smul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]

section General

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `‖2π ‖ξ‖ 𝓕 f‖_{L²} = |f|_{\dot H^1}`. -/
private theorem eLpNorm_sqrtNegLaplacianSymbol_smul_fourier (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) 2 volume =
      Lp.eHomogeneousSobolevNorm f 1 := by
  simp [Lp.eHomogeneousSobolevNorm_def]

/-- The weighted Fourier transform `ξ ↦ 2π ‖ξ‖ 𝓕 f(ξ)` is square integrable exactly when
`|f|_{\dot H^1} = ‖∇f‖₂` is finite. -/
theorem memLp_sqrtNegLaplacianSymbol_smul_fourier_iff {f : Lp F 2 (volume : Measure E)} :
    MemLp (fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) 2 volume ↔
      Lp.eHomogeneousSobolevNorm f 1 ≠ ∞ := by
  rw [memLp_iff, eLpNorm_sqrtNegLaplacianSymbol_smul_fourier, lt_top_iff_ne_top]

/-- An `L²` representative `a` of the weighted Fourier transform `ξ ↦ 2π ‖ξ‖ 𝓕 f(ξ)` has norm
`|f|_{\dot H^1} = ‖∇f‖₂`. -/
theorem eNorm_eq_eHomogeneousSobolevNorm_of_ae_eq {f a : Lp F 2 (volume : Measure E)}
    (ha : a =ᵐ[volume] fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) :
    ‖a‖ₑ = Lp.eHomogeneousSobolevNorm f 1 := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae ha, eLpNorm_sqrtNegLaplacianSymbol_smul_fourier]

/-! ### Free waves -/

/-- The symbol `-sin(2π t ‖ξ‖)`, which `∂ₜ cos(tD) = -sin(tD) D` multiplies `D f` by. -/
private theorem memLp_neg_sin (t : ℝ) :
    MemLp (fun ξ : E ↦ ((-Real.sin (t * sqrtNegLaplacianSymbol ξ) : ℝ) : ℂ)) ∞ volume :=
  memLp_top_of_bound (continuous_ofReal.comp ((Real.continuous_sin.comp
      (continuous_const.mul sqrtNegLaplacianSymbol.continuous)).neg)).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ ↦ by
      rw [norm_real, norm_neg, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _)

/-- `∂ₜ cos(tD) f = -sin(tD) D f` in `L²`, for `f` with `D f ∈ L²`: here `𝓕 h = 2π ‖ξ‖ 𝓕 f`. -/
private theorem hasDerivAt_waveCosPropagator_apply_of_fourier {f h : Lp F 2 (volume : Measure E)}
    (hh : 𝓕 h =ᵐ[volume] fun ξ ↦ (sqrtNegLaplacianSymbol ξ : ℂ) • 𝓕 f ξ) (t : ℝ) :
    HasDerivAt (fun s ↦ waveCosPropagator F s f)
      (Lp.fourierMultiplierCLM F ((memLp_neg_sin t).toLp _) h) t := by
  simp only [waveCosPropagator_def]
  refine Lp.hasDerivAt_fourierMultiplierCLM_toLp_apply memLp_waveCosSymbol (memLp_neg_sin t)
    (a := fun ξ ↦ (sqrtNegLaplacianSymbol ξ : ℂ)) (C := 1) hh
    (Eventually.of_forall fun ξ ↦ ?_) (Eventually.of_forall fun s ↦ Eventually.of_forall fun ξ ↦ ?_)
  · simp only [waveCosSymbol_apply]
    exact (((hasDerivAt_id' t).mul_const _).cos.ofReal_comp).congr_deriv (by push_cast; ring)
  · rw [waveCosSymbol_apply, waveCosSymbol_apply, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      norm_real, Real.norm_of_nonneg (sqrtNegLaplacianSymbol_nonneg ξ), one_mul]
    exact (Real.abs_cos_sub_cos_le _ _).trans_eq (by
      rw [← sub_mul, abs_mul, abs_of_nonneg (sqrtNegLaplacianSymbol_nonneg ξ), mul_comm])

/-- `D f` exists in `L²` when `|f|_{\dot H^1}` is finite. -/
private theorem exists_fourier_ae_eq_sqrtNegLaplacianSymbol_smul {f : Lp F 2 (volume : Measure E)}
    (hf : Lp.eHomogeneousSobolevNorm f 1 ≠ ∞) :
    ∃ h : Lp F 2 (volume : Measure E),
      𝓕 h =ᵐ[volume] fun ξ ↦ (sqrtNegLaplacianSymbol ξ : ℂ) • 𝓕 f ξ := by
  have hmem : MemLp (fun ξ ↦ (sqrtNegLaplacianSymbol ξ : ℂ) • 𝓕 f ξ) 2 volume := by
    simpa only [Complex.coe_smul] using memLp_sqrtNegLaplacianSymbol_smul_fourier_iff.2 hf
  exact ⟨𝓕⁻ (hmem.toLp _), by rw [fourier_fourierInv_eq]; exact hmem.coeFn_toLp⟩

/-- **The free wave is differentiable in `L²` for data in `\dot H^1`**: if `|f|_{\dot H^1}` is
finite, then `t ↦ cos(tD) f` is differentiable in `L²`. -/
theorem differentiable_waveCosPropagator_apply {f : Lp F 2 (volume : Measure E)}
    (hf : Lp.eHomogeneousSobolevNorm f 1 ≠ ∞) :
    Differentiable ℝ fun t ↦ waveCosPropagator F t f := fun t ↦ by
  obtain ⟨h, hh⟩ := exists_fourier_ae_eq_sqrtNegLaplacianSymbol_smul hf
  exact (hasDerivAt_waveCosPropagator_apply_of_fourier hh t).differentiableAt

/-- **The velocity of a free wave on the Fourier side.** If `|f|_{\dot H^1}` is finite and `v` is
the `L²` derivative at time `t` of the free wave `u(t) = cos(tD) f + D⁻¹ sin(tD) g`, then
`𝓕 v = -2π ‖ξ‖ sin(2π t ‖ξ‖) 𝓕 f + cos(2π t ‖ξ‖) 𝓕 g`. -/
theorem coeFn_fourier_of_hasDerivAt_waveCosPropagator_add_waveSinPropagator
    {f g v : Lp F 2 (volume : Measure E)} (hf : Lp.eHomogeneousSobolevNorm f 1 ≠ ∞) {t : ℝ}
    (hv : HasDerivAt (fun s ↦ waveCosPropagator F s f + waveSinPropagator F s g) v t) :
    𝓕 v =ᵐ[volume] fun ξ ↦
      (-(sqrtNegLaplacianSymbol ξ * Real.sin (t * sqrtNegLaplacianSymbol ξ))) • 𝓕 f ξ +
        waveCosSymbol t ξ • 𝓕 g ξ := by
  obtain ⟨h, hh⟩ := exists_fourier_ae_eq_sqrtNegLaplacianSymbol_smul hf
  rw [hv.unique ((hasDerivAt_waveCosPropagator_apply_of_fourier hh t).add
    (hasDerivAt_waveSinPropagator_apply g t)), FourierTransform.fourier_add]
  filter_upwards [Lp.coeFn_add (𝓕 (Lp.fourierMultiplierCLM F ((memLp_neg_sin t).toLp _) h))
      (𝓕 (waveCosPropagator F t g)),
    Lp.coeFn_fourier_fourierMultiplierCLM_toLp h (memLp_neg_sin (E := E) t), hh,
    coeFn_fourier_waveCosPropagator t g] with ξ hadd hmul hhξ hcos
  rw [hadd, Pi.add_apply, hmul, hhξ, hcos, smul_smul, ← Complex.coe_smul]
  push_cast
  ring_nf

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The phase identity `exp(iθ) (cos θ - i sin θ) = 1`. -/
private theorem phaseSymbol_mul_cos_sub_I_mul_sin (t : ℝ) (ξ : E) :
    phaseSymbol sqrtNegLaplacianSymbol t ξ *
      ((Real.cos (t * sqrtNegLaplacianSymbol ξ) : ℂ) -
        I * (Real.sin (t * sqrtNegLaplacianSymbol ξ) : ℂ)) = 1 := by
  rw [phaseSymbol_apply, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hcs : (Real.cos (t * sqrtNegLaplacianSymbol ξ) : ℂ) ^ 2 +
      (Real.sin (t * sqrtNegLaplacianSymbol ξ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (t * sqrtNegLaplacianSymbol ξ)
  linear_combination hcs - (Real.sin (t * sqrtNegLaplacianSymbol ξ) : ℂ) ^ 2 * I_sq

/-- Along a free wave `u(s) = cos(sD) f + D⁻¹ sin(sD) g` with velocity `v` at time `t`, the
phase-shifted combination `exp(2πi t ‖ξ‖) (2π ‖ξ‖ 𝓕 u(t) + i 𝓕 v)` is the combination
`2π ‖ξ‖ 𝓕 f + i 𝓕 g` of the data. -/
private theorem phaseSymbol_smul_ae_eq_of_hasDerivAt {f g v : Lp F 2 (volume : Measure E)}
    (hf : Lp.eHomogeneousSobolevNorm f 1 ≠ ∞) {t : ℝ}
    (hv : HasDerivAt (fun s ↦ waveCosPropagator F s f + waveSinPropagator F s g) v t) :
    (fun ξ ↦ phaseSymbol sqrtNegLaplacianSymbol t ξ •
        (sqrtNegLaplacianSymbol ξ • 𝓕 (waveCosPropagator F t f + waveSinPropagator F t g) ξ +
          I • 𝓕 v ξ)) =ᵐ[volume]
      fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ + I • 𝓕 g ξ := by
  have hu : 𝓕 (waveCosPropagator F t f + waveSinPropagator F t g) =ᵐ[volume]
      fun ξ ↦ waveCosSymbol t ξ • 𝓕 f ξ + waveSinSymbol t ξ • 𝓕 g ξ := by
    rw [FourierTransform.fourier_add]
    filter_upwards [Lp.coeFn_add (𝓕 (waveCosPropagator F t f)) (𝓕 (waveSinPropagator F t g)),
      coeFn_fourier_waveCosPropagator t f, coeFn_fourier_waveSinPropagator t g]
      with ξ hadd hcos hsin
    rw [hadd, Pi.add_apply, hcos, hsin]
  filter_upwards [coeFn_fourier_of_hasDerivAt_waveCosPropagator_add_waveSinPropagator hf hv, hu]
    with ξ hvξ huξ
  have hP := phaseSymbol_mul_cos_sub_I_mul_sin t ξ
  have hω := sqrtNegLaplacianSymbol_mul_waveSinSymbol t ξ
  rw [hvξ, huξ, waveCosSymbol_apply]
  simp only [← Complex.coe_smul, smul_add, smul_smul]
  push_cast at hω ⊢
  linear_combination (norm := module)
    ((sqrtNegLaplacianSymbol ξ : ℂ) * hP) • 𝓕 f ξ +
      (I * hP + phaseSymbol sqrtNegLaplacianSymbol t ξ * hω +
        phaseSymbol sqrtNegLaplacianSymbol t ξ * sin (t * sqrtNegLaplacianSymbol ξ) * I_sq) • 𝓕 g ξ

end General

/-- **The energy identity for data in `\dot H^1 × L²`.** If `a` represents the weighted Fourier
transform `2π ‖ξ‖ 𝓕 f` of the position `f`, the squared `L²` norms of the two profiles of
`(a, 𝓕 g)` add up to `2 (|f|²_{\dot H^1} + ‖g‖₂²) = 2 (‖∇f‖₂² + ‖g‖₂²)`. -/
theorem norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq_of_ae_eq
    {f g a : Lp ℂ 2 (volume : Measure E)}
    (ha : a =ᵐ[volume] fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) (t : ℝ) :
    ‖waveProfile 1 t a (𝓕 g)‖ ^ 2 + ‖waveProfile (-1) t a (𝓕 g)‖ ^ 2 =
      2 * ((Lp.eHomogeneousSobolevNorm f 1).toReal ^ 2 + ‖g‖ ^ 2) := by
  rw [norm_waveProfile_one_sq_add_norm_waveProfile_neg_one_sq, Lp.norm_fourier_eq,
    ← eNorm_eq_eHomogeneousSobolevNorm_of_ae_eq ha, toReal_eNorm]

/-- **The first profile of a free wave is constant.** Let `v` be the `L²` derivative at time `t`
of the free wave `u(s) = cos(sD) f + D⁻¹ sin(sD) g`, and let `a₀` and `a` represent the weighted
Fourier transforms `2π ‖ξ‖ 𝓕 f` and `2π ‖ξ‖ 𝓕 u(t)`. Then the profile of `(a, 𝓕 v)` at time `t`
is the profile of `(a₀, 𝓕 g)` at time `0`. -/
theorem waveProfile_one_eq_of_hasDerivAt {f g v a₀ a : Lp ℂ 2 (volume : Measure E)}
    (ha₀ : a₀ =ᵐ[volume] fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) {t : ℝ}
    (hv : HasDerivAt (fun s ↦ waveCosPropagator ℂ s f + waveSinPropagator ℂ s g) v t)
    (ha : a =ᵐ[volume] fun ξ ↦
      sqrtNegLaplacianSymbol ξ • 𝓕 (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) ξ) :
    waveProfile 1 t a (𝓕 v) = waveProfile 1 0 a₀ (𝓕 g) := by
  have hf : Lp.eHomogeneousSobolevNorm f 1 ≠ ∞ := by
    rw [← eNorm_eq_eHomogeneousSobolevNorm_of_ae_eq ha₀]
    exact eNorm_ne_top
  rw [waveProfile_time_zero]
  refine Lp.ext ?_
  filter_upwards [coeFn_waveProfile 1 t a (𝓕 v), phaseSymbol_smul_ae_eq_of_hasDerivAt hf hv, ha,
    ha₀, Lp.coeFn_add a₀ ((((1 : ℝ) : ℂ) * I) • 𝓕 g), Lp.coeFn_smul (((1 : ℝ) : ℂ) * I) (𝓕 g)]
    with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₅, Pi.add_apply, h₆, Pi.smul_apply, h₃, h₄]
  simpa only [ofReal_one, one_mul, smul_eq_mul] using h₂

/-- **The second profile of a free wave is constant.** Under the hypotheses of
`TauCeti.waveProfile_one_eq_of_hasDerivAt`, the profile
`exp(-2πi t ‖ξ‖) (2π ‖ξ‖ 𝓕 u(t) - i 𝓕 v)` is the profile `2π ‖ξ‖ 𝓕 f - i 𝓕 g` of the data. -/
theorem waveProfile_neg_one_eq_of_hasDerivAt {f g v a₀ a : Lp ℂ 2 (volume : Measure E)}
    (ha₀ : a₀ =ᵐ[volume] fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) {t : ℝ}
    (hv : HasDerivAt (fun s ↦ waveCosPropagator ℂ s f + waveSinPropagator ℂ s g) v t)
    (ha : a =ᵐ[volume] fun ξ ↦
      sqrtNegLaplacianSymbol ξ • 𝓕 (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) ξ) :
    waveProfile (-1) t a (𝓕 v) = waveProfile (-1) 0 a₀ (𝓕 g) := by
  have hf : Lp.eHomogeneousSobolevNorm f 1 ≠ ∞ := by
    rw [← eNorm_eq_eHomogeneousSobolevNorm_of_ae_eq ha₀]
    exact eNorm_ne_top
  -- The time-reversed curve `s ↦ u(-s)` is the free wave with data `(f, -g)`.
  have hrev : HasDerivAt (fun s ↦ waveCosPropagator ℂ s f + waveSinPropagator ℂ s (-g)) (-v)
      (-t) := by
    have h := hv.scomp_of_eq (-t) (hasDerivAt_neg (-t)) (neg_neg t).symm
    simp only [Function.comp_def, neg_smul, one_smul] at h
    simpa only [waveCosPropagator_neg, waveSinPropagator_neg, map_neg, neg_apply, neg_neg] using h
  have h₂ := phaseSymbol_smul_ae_eq_of_hasDerivAt hf hrev
  simp only [waveCosPropagator_neg, waveSinPropagator_neg, map_neg, neg_apply, neg_neg,
    FourierTransform.fourier_neg] at h₂
  rw [waveProfile_time_zero]
  refine Lp.ext ?_
  filter_upwards [coeFn_waveProfile (-1) t a (𝓕 v), h₂, ha, ha₀,
    Lp.coeFn_add a₀ ((((-1 : ℝ) : ℂ) * I) • 𝓕 g), Lp.coeFn_smul (((-1 : ℝ) : ℂ) * I) (𝓕 g),
    Lp.coeFn_neg (𝓕 v), Lp.coeFn_neg (𝓕 g)] with ξ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [h₁, h₅, Pi.add_apply, h₆, Pi.smul_apply, h₃, h₄]
  rw [h₇, h₈, Pi.neg_apply, Pi.neg_apply] at h₂
  simp only [neg_one_mul, ofReal_neg, ofReal_one, smul_eq_mul] at h₂ ⊢
  linear_combination h₂

/-! ### Scattering -/

/-- A curve `(a, b)` of Fourier data in `L²` (`a(t) = D û(t)` the weighted Fourier transform of a
position `u(t)` and `b(t) = 𝓕 v(t)` that of a velocity `v(t)`) **scatters** in
`\dot H^1 × L²` as `t → ∞` when both of its profiles `waveProfile (±1) t (a t) (b t)` converge in
`L²`. -/
def WaveScattersAtTop (a b : ℝ → Lp ℂ 2 (volume : Measure E)) : Prop :=
  (∃ φ, Tendsto (fun t ↦ waveProfile 1 t (a t) (b t)) atTop (𝓝 φ)) ∧
    ∃ φ, Tendsto (fun t ↦ waveProfile (-1) t (a t) (b t)) atTop (𝓝 φ)

/-- **Free waves scatter.** If `v t` is the `L²` derivative of the free wave
`u(t) = cos(tD) f + D⁻¹ sin(tD) g` at every time and `a t` represents the weighted Fourier
transform `2π ‖ξ‖ 𝓕 u(t)`, then `(a, 𝓕 v)` scatters: both profiles are constant. -/
theorem waveScattersAtTop_waveCosPropagator_add_waveSinPropagator
    {f g : Lp ℂ 2 (volume : Measure E)} {a v : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hv : ∀ t, HasDerivAt (fun s ↦ waveCosPropagator ℂ s f + waveSinPropagator ℂ s g) (v t) t)
    (ha : ∀ t, a t =ᵐ[volume] fun ξ ↦
      sqrtNegLaplacianSymbol ξ • 𝓕 (waveCosPropagator ℂ t f + waveSinPropagator ℂ t g) ξ) :
    WaveScattersAtTop a fun t ↦ 𝓕 (v t) := by
  have ha₀ := ha 0
  simp only [waveCosPropagator_zero, waveSinPropagator_zero, ContinuousLinearMap.id_apply,
    zero_apply, add_zero] at ha₀
  exact ⟨⟨_, tendsto_const_nhds.congr fun t ↦
      (waveProfile_one_eq_of_hasDerivAt ha₀ (hv t) (ha t)).symm⟩,
    ⟨_, tendsto_const_nhds.congr fun t ↦
      (waveProfile_neg_one_eq_of_hasDerivAt ha₀ (hv t) (ha t)).symm⟩⟩

/-- If the profiles of `(a', b')` with sign `s` converge to `φ` and `(a, b)` approaches
`(a', b')` in `L² × L²`, then the profiles of `(a, b)` converge to `φ` too. -/
private theorem tendsto_waveProfile_of_tendsto_sub {s : ℝ}
    {a b a' b' : ℝ → Lp ℂ 2 (volume : Measure E)} {φ : Lp ℂ 2 (volume : Measure E)}
    (h : Tendsto (fun t ↦ waveProfile s t (a' t) (b' t)) atTop (𝓝 φ))
    (ha : Tendsto (fun t ↦ ‖a t - a' t‖) atTop (𝓝 0))
    (hb : Tendsto (fun t ↦ ‖b t - b' t‖) atTop (𝓝 0)) :
    Tendsto (fun t ↦ waveProfile s t (a t) (b t)) atTop (𝓝 φ) := by
  have hd : Tendsto (fun t ↦ waveProfile s t (a t) (b t) - waveProfile s t (a' t) (b' t)) atTop
      (𝓝 0) :=
    squeeze_zero_norm (fun t ↦ norm_waveProfile_sub_waveProfile_le s t _ _ _ _)
      (by simpa using ha.add (hb.const_mul |s|))
  simpa using hd.add h

/-- **Scattering is stable under perturbations that vanish in the energy space.** If `(a', b')`
scatters and `‖a(t) - a'(t)‖₂ → 0` and `‖b(t) - b'(t)‖₂ → 0`, then `(a, b)` scatters, with the
same limiting profiles. When `a(t)` and `a'(t)` represent `D û(t)` and `D û'(t)`, the first
condition is `|u(t) - u'(t)|_{\dot H^1} → 0` (`TauCeti.eNorm_eq_eHomogeneousSobolevNorm_of_ae_eq`);
in particular, a curve that approaches a free wave with data in `\dot H^1 × L²` scatters. -/
theorem WaveScattersAtTop.of_tendsto_sub {a b a' b' : ℝ → Lp ℂ 2 (volume : Measure E)}
    (h : WaveScattersAtTop a' b') (ha : Tendsto (fun t ↦ ‖a t - a' t‖) atTop (𝓝 0))
    (hb : Tendsto (fun t ↦ ‖b t - b' t‖) atTop (𝓝 0)) : WaveScattersAtTop a b := by
  obtain ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ := h
  exact ⟨⟨φ, tendsto_waveProfile_of_tendsto_sub hφ ha hb⟩,
    ⟨ψ, tendsto_waveProfile_of_tendsto_sub hψ ha hb⟩⟩

end TauCeti
