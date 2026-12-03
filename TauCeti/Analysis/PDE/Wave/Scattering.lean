/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Wave.Propagator
public import TauCeti.Analysis.Sobolev.Homogeneous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Scattering profiles of the wave equation

On a finite-dimensional real inner product space `E`, let `D = √(-Δ)` be the Fourier multiplier
with symbol `ω(ξ) = 2π ‖ξ‖` (`TauCeti.sqrtNegLaplacianSymbol`). For a position `f` and a
velocity `g` in `L²(E, F)` and a time `t`, the **scattering profile**

`waveProfile t f g (ξ) = exp(2πi t ‖ξ‖) (2π ‖ξ‖ 𝓕 f(ξ) + i 𝓕 g(ξ))`

(`TauCeti.waveProfile`) is a function on the frequency side; the second profile
`exp(-2πi t ‖ξ‖) (2π ‖ξ‖ 𝓕 f(ξ) - i 𝓕 g(ξ))` is `waveProfile (-t) f (-g)`, the first profile of
the time-reversed pair. The profiles are the Fourier transforms of the half-wave components
`exp(±itD) (D f ± i g)` of the pair `(f, g)`. Along a free wave they do not move, and they measure
the energy:

* **Energy-space membership** (`TauCeti.memLp_waveProfile_iff`). A profile is square integrable
  exactly when `|f|_{\dot H^1} = ‖∇f‖₂` is finite.
* **The energy identity** (`TauCeti.eLpNorm_waveProfile_sq_add_eLpNorm_waveProfile_neg_sq`). The
  squared `L²` norms of the two profiles add up to `2 (‖∇f‖₂² + ‖g‖₂²)`.
* **Free waves** (`TauCeti.waveProfile_ae_eq_of_hasDerivAt`,
  `TauCeti.waveProfile_neg_ae_eq_of_hasDerivAt`). For `|f|_{\dot H^1} < ∞` the free wave
  `u(t) = cos(tD) f + D⁻¹ sin(tD) g` is differentiable in `L²`
  (`TauCeti.differentiable_waveCosPropagator_apply`), and both profiles of `(u(t), ∂ₜu(t))` are
  independent of `t`.

A pair of curves `(u, v)` in `L²`, a position and a velocity, **scatters** in `\dot H^1 × L²` as
`t → ∞` when both of its profiles converge in `L²` (`TauCeti.WaveScattersAtTop`). Free waves with
data in `\dot H^1 × L²` scatter
(`TauCeti.waveScattersAtTop_waveCosPropagator_add_waveSinPropagator`), and so does every pair whose
distance in `\dot H^1 × L²` to a scattering pair tends to `0`
(`TauCeti.WaveScattersAtTop.of_tendsto_sub`), since the profiles are Lipschitz in the data
(`TauCeti.eLpNorm_waveProfile_sub_waveProfile_le`).

## The arguments

The free wave has Fourier transform `cos(tω) 𝓕 f + ω⁻¹ sin(tω) 𝓕 g` and velocity
`-ω sin(tω) 𝓕 f + cos(tω) 𝓕 g`, so `ω 𝓕 u(t) + i 𝓕 ∂ₜu(t) = exp(-itω) (ω 𝓕 f + i 𝓕 g)`. The
velocity exists in `L²` when `ω 𝓕 f` is square integrable: the difference quotients of `cos(tω)`
are bounded by `ω`, so dominated convergence on the Fourier side applies
(`MeasureTheory.Lp.hasDerivAt_fourierMultiplierCLM_toLp_apply`). The energy identity is the
parallelogram law `‖a + i b‖² + ‖a - i b‖² = 2 (‖a‖² + ‖b‖²)` at every frequency, together with
Plancherel's theorem for `g`.

## References

* T. Tao, *Nonlinear Dispersive Equations: Local and Global Analysis*, CBMS Regional Conference
  Series in Mathematics 106, AMS, 2006 (the half-wave decomposition of free waves and scattering).
-/

public section

noncomputable section

open scoped FourierTransform ENNReal Topology
open MeasureTheory Filter Complex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-! ### The profiles -/

/-- The **scattering profile** of the position `f` and the velocity `g` at time `t`, the function
`ξ ↦ exp(2πi t ‖ξ‖) (2π ‖ξ‖ 𝓕 f(ξ) + i 𝓕 g(ξ))` on the frequency side. It is constant in `t`
along a free wave (`TauCeti.waveProfile_ae_eq_of_hasDerivAt`). The second profile
`exp(-2πi t ‖ξ‖) (2π ‖ξ‖ 𝓕 f(ξ) - i 𝓕 g(ξ))` is `waveProfile (-t) f (-g)`. -/
def waveProfile (t : ℝ) (f g : Lp F 2 (volume : Measure E)) (ξ : E) : F :=
  phaseSymbol sqrtNegLaplacianSymbol t ξ • (sqrtNegLaplacianSymbol ξ • 𝓕 f ξ + I • 𝓕 g ξ)

theorem waveProfile_def (t : ℝ) (f g : Lp F 2 (volume : Measure E)) :
    waveProfile t f g = fun ξ ↦
      phaseSymbol sqrtNegLaplacianSymbol t ξ • (sqrtNegLaplacianSymbol ξ • 𝓕 f ξ + I • 𝓕 g ξ) :=
  (rfl)

theorem aestronglyMeasurable_waveProfile (t : ℝ) (f g : Lp F 2 (volume : Measure E)) :
    AEStronglyMeasurable (waveProfile t f g) volume :=
  (continuous_phaseSymbol _ t).aestronglyMeasurable.smul
    ((sqrtNegLaplacianSymbol.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)).add
      ((Lp.aestronglyMeasurable _).const_smul I))

/-- The phase `exp(2πi t ‖ξ‖)` is unimodular, so the norm of a profile does not depend on `t`. -/
@[simp]
theorem norm_waveProfile (t : ℝ) (f g : Lp F 2 (volume : Measure E)) (ξ : E) :
    ‖waveProfile t f g ξ‖ = ‖sqrtNegLaplacianSymbol ξ • 𝓕 f ξ + I • 𝓕 g ξ‖ := by
  rw [waveProfile_def, norm_smul, norm_phaseSymbol, one_mul]

/-- The profiles are linear in the data: the profile of a difference is the difference of the
profiles. -/
theorem waveProfile_sub (t : ℝ) (f₁ f₂ g₁ g₂ : Lp F 2 (volume : Measure E)) :
    waveProfile t (f₁ - f₂) (g₁ - g₂) =ᵐ[volume] waveProfile t f₁ g₁ - waveProfile t f₂ g₂ := by
  filter_upwards [Lp.coeFn_sub (𝓕 f₁) (𝓕 f₂), Lp.coeFn_sub (𝓕 g₁) (𝓕 g₂)] with ξ hf hg
  simp only [waveProfile_def, Pi.sub_apply, FourierTransform.fourier_sub]
  rw [hf, hg, Pi.sub_apply, Pi.sub_apply, ← smul_sub]
  congr 1
  simp only [smul_sub]
  abel

/-- `‖2π ‖ξ‖ 𝓕 f‖_{L²} = |f|_{\dot H^1}`. -/
private theorem eLpNorm_sqrtNegLaplacianSymbol_smul_fourier (f : Lp F 2 (volume : Measure E)) :
    eLpNorm (fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) 2 volume =
      Lp.eHomogeneousSobolevNorm f 1 := by
  simp [Lp.eHomogeneousSobolevNorm_def]

private theorem eLpNorm_I_smul_fourier (g : Lp F 2 (volume : Measure E)) :
    eLpNorm (fun ξ ↦ I • 𝓕 g ξ) 2 volume = ‖g‖ₑ := by
  refine (eLpNorm_congr_norm_ae ((Lp.aestronglyMeasurable _).const_smul I)
    (Lp.aestronglyMeasurable (𝓕 g)) (ae_of_all _ fun ξ ↦ ?_)).trans ?_
  · rw [Pi.smul_apply, norm_smul, norm_I, one_mul]
  · rw [← Lp.eNorm_def, ← ofReal_norm, Lp.norm_fourier_eq, ofReal_norm]

/-- A profile is square integrable exactly when `|f|_{\dot H^1} = ‖∇f‖₂` is finite. -/
theorem memLp_waveProfile_iff {t : ℝ} {f g : Lp F 2 (volume : Measure E)} :
    MemLp (waveProfile t f g) 2 volume ↔ Lp.eHomogeneousSobolevNorm f 1 ≠ ∞ := by
  have hg : MemLp (fun ξ ↦ I • 𝓕 g ξ) 2 volume := (Lp.memLp (𝓕 g)).const_smul I
  have hD : AEStronglyMeasurable (fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) volume :=
    sqrtNegLaplacianSymbol.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  rw [memLp_congr_norm (aestronglyMeasurable_waveProfile t f g) (hD.add hg.aestronglyMeasurable)
    (ae_of_all _ (norm_waveProfile t f g)), ← eLpNorm_sqrtNegLaplacianSymbol_smul_fourier,
    ← lt_top_iff_ne_top, ← memLp_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h.add hg⟩
  simpa [Pi.sub_def] using h.sub hg

/-- The profile is bounded by the energy norm of the data:
`‖waveProfile t f g‖₂ ≤ |f|_{\dot H^1} + ‖g‖₂`. -/
theorem eLpNorm_waveProfile_le (t : ℝ) (f g : Lp F 2 (volume : Measure E)) :
    eLpNorm (waveProfile t f g) 2 volume ≤ Lp.eHomogeneousSobolevNorm f 1 + ‖g‖ₑ := by
  have hD : AEStronglyMeasurable (fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ) volume :=
    sqrtNegLaplacianSymbol.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hI : AEStronglyMeasurable (fun ξ ↦ I • 𝓕 g ξ) volume :=
    (Lp.aestronglyMeasurable _).const_smul I
  rw [eLpNorm_congr_norm_ae (aestronglyMeasurable_waveProfile t f g) (hD.add hI)
    (ae_of_all _ (norm_waveProfile t f g)), ← eLpNorm_sqrtNegLaplacianSymbol_smul_fourier,
    ← eLpNorm_I_smul_fourier]
  exact eLpNorm_add_le one_le_two

/-- **The profiles are Lipschitz in the data**: the profiles of `(f₁, g₁)` and `(f₂, g₂)` are
`L²`-close when `f₁ - f₂` is small in `\dot H^1` and `g₁ - g₂` in `L²`. -/
theorem eLpNorm_waveProfile_sub_waveProfile_le (t : ℝ)
    (f₁ f₂ g₁ g₂ : Lp F 2 (volume : Measure E)) :
    eLpNorm (waveProfile t f₁ g₁ - waveProfile t f₂ g₂) 2 volume ≤
      Lp.eHomogeneousSobolevNorm (f₁ - f₂) 1 + ‖g₁ - g₂‖ₑ := by
  rw [← eLpNorm_congr_ae (waveProfile_sub t f₁ f₂ g₁ g₂)]
  exact eLpNorm_waveProfile_le t _ _

/-- **The energy identity of the profiles.** The squared `L²` norms of the two profiles
`exp(±2πi t ‖ξ‖) (2π ‖ξ‖ 𝓕 f ± i 𝓕 g)` add up to twice the energy norm
`|f|²_{\dot H^1} + ‖g‖₂² = ‖∇f‖₂² + ‖g‖₂²`. -/
theorem eLpNorm_waveProfile_sq_add_eLpNorm_waveProfile_neg_sq (t : ℝ)
    (f g : Lp F 2 (volume : Measure E)) :
    eLpNorm (waveProfile t f g) 2 volume ^ 2 + eLpNorm (waveProfile (-t) f (-g)) 2 volume ^ 2 =
      2 * (Lp.eHomogeneousSobolevNorm f 1 ^ 2 + ‖g‖ₑ ^ 2) := by
  set a : E → F := fun ξ ↦ sqrtNegLaplacianSymbol ξ • 𝓕 f ξ
  set b : E → F := fun ξ ↦ I • 𝓕 g ξ
  have ha : AEStronglyMeasurable a volume :=
    sqrtNegLaplacianSymbol.continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable _)
  have hb : AEStronglyMeasurable b volume := (Lp.aestronglyMeasurable _).const_smul I
  have hminus : ∀ᵐ ξ ∂volume, ‖waveProfile (-t) f (-g) ξ‖ₑ ^ 2 = ‖a ξ - b ξ‖ₑ ^ 2 := by
    filter_upwards [Lp.coeFn_neg (𝓕 g)] with ξ hξ
    rw [← ofReal_norm, ← ofReal_norm, norm_waveProfile, FourierTransform.fourier_neg, hξ,
      Pi.neg_apply, smul_neg, ← sub_eq_add_neg]
  have hplus : ∀ ξ, ‖waveProfile t f g ξ‖ₑ ^ 2 = ‖a ξ + b ξ‖ₑ ^ 2 := fun ξ ↦ by
    rw [← ofReal_norm, ← ofReal_norm, norm_waveProfile]
  have hA : Lp.eHomogeneousSobolevNorm f 1 ^ 2 = ∫⁻ ξ, ‖a ξ‖ₑ ^ 2 := by
    rw [← eLpNorm_sqrtNegLaplacianSymbol_smul_fourier]
    exact eLpNorm_two_sq_eq_lintegral ha
  have hB : ‖g‖ₑ ^ 2 = ∫⁻ ξ, ‖b ξ‖ₑ ^ 2 := by
    rw [← eLpNorm_I_smul_fourier]
    exact eLpNorm_two_sq_eq_lintegral hb
  rw [eLpNorm_two_sq_eq_lintegral (aestronglyMeasurable_waveProfile _ _ _),
    eLpNorm_two_sq_eq_lintegral (aestronglyMeasurable_waveProfile _ _ _), lintegral_congr hplus,
    lintegral_congr_ae hminus, hA, hB,
    ← lintegral_add_left' (f := fun ξ ↦ ‖a ξ + b ξ‖ₑ ^ 2) ((ha.add hb).eNorm.pow_const 2),
    ← lintegral_add_left' (f := fun ξ ↦ ‖a ξ‖ₑ ^ 2) (ha.eNorm.pow_const 2),
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  -- The parallelogram law at every frequency.
  refine lintegral_congr fun ξ ↦ ?_
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two, parallelogram_law_with_norm ℂ (a ξ) (b ξ)]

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
    rw [memLp_iff]
    simpa only [Complex.coe_smul, eLpNorm_sqrtNegLaplacianSymbol_smul_fourier] using
      hf.lt_top
  exact ⟨𝓕⁻ (hmem.toLp _), by rw [FourierTransform.fourier_fourierInv_eq]; exact hmem.coeFn_toLp⟩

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

/-- **The profile of a free wave is constant.** If `|f|_{\dot H^1}` is finite and `v` is the `L²`
derivative at time `t` of the free wave `u(s) = cos(sD) f + D⁻¹ sin(sD) g`, then the profile of
`(u(t), v)` at time `t` is the profile of the data `(f, g)` at time `0`. -/
theorem waveProfile_ae_eq_of_hasDerivAt {f g v : Lp F 2 (volume : Measure E)}
    (hf : Lp.eHomogeneousSobolevNorm f 1 ≠ ∞) {t : ℝ}
    (hv : HasDerivAt (fun s ↦ waveCosPropagator F s f + waveSinPropagator F s g) v t) :
    waveProfile t (waveCosPropagator F t f + waveSinPropagator F t g) v =ᵐ[volume]
      waveProfile 0 f g := by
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
  simp only [waveProfile_def]
  rw [hvξ, huξ, phaseSymbol_zero, one_smul, waveCosSymbol_apply]
  simp only [← Complex.coe_smul, smul_add, smul_smul]
  push_cast at hω ⊢
  linear_combination (norm := module)
    ((sqrtNegLaplacianSymbol ξ : ℂ) * hP) • 𝓕 f ξ +
      (I * hP + phaseSymbol sqrtNegLaplacianSymbol t ξ * hω +
        phaseSymbol sqrtNegLaplacianSymbol t ξ * sin (t * sqrtNegLaplacianSymbol ξ) * I_sq) • 𝓕 g ξ

/-- **The second profile of a free wave is constant.** Under the hypotheses of
`TauCeti.waveProfile_ae_eq_of_hasDerivAt`, the profile
`exp(-2πi t ‖ξ‖) (2π ‖ξ‖ 𝓕 u(t) - i 𝓕 v)` of `(u(t), v)` is the profile
`2π ‖ξ‖ 𝓕 f - i 𝓕 g` of the data. -/
theorem waveProfile_neg_ae_eq_of_hasDerivAt {f g v : Lp F 2 (volume : Measure E)}
    (hf : Lp.eHomogeneousSobolevNorm f 1 ≠ ∞) {t : ℝ}
    (hv : HasDerivAt (fun s ↦ waveCosPropagator F s f + waveSinPropagator F s g) v t) :
    waveProfile (-t) (waveCosPropagator F t f + waveSinPropagator F t g) (-v) =ᵐ[volume]
      waveProfile 0 f (-g) := by
  -- The time-reversed curve `s ↦ u(-s)` is the free wave with data `(f, -g)`.
  have hrev : HasDerivAt (fun s ↦ waveCosPropagator F s f + waveSinPropagator F s (-g)) (-v)
      (-t) := by
    have h := hv.scomp_of_eq (-t) (hasDerivAt_neg (-t)) (neg_neg t).symm
    simp only [Function.comp_def, neg_smul, one_smul] at h
    simpa only [waveCosPropagator_neg, waveSinPropagator_neg, map_neg, neg_apply, neg_neg] using h
  simpa only [waveCosPropagator_neg, waveSinPropagator_neg, map_neg, neg_apply, neg_neg] using
    waveProfile_ae_eq_of_hasDerivAt hf hrev

/-! ### Scattering -/

/-- A pair of curves `(u, v)` in `L²(E, F)`, a position and a velocity, **scatters** in
`\dot H^1 × L²` as `t → ∞` when both of its profiles converge in `L²`: there are `φ₊, φ₋ ∈ L²`
with `‖waveProfile t (u t) (v t) - φ₊‖₂ → 0` and `‖waveProfile (-t) (u t) (-v t) - φ₋‖₂ → 0`. -/
def WaveScattersAtTop (u v : ℝ → Lp F 2 (volume : Measure E)) : Prop :=
  (∃ φ : Lp F 2 (volume : Measure E),
      Tendsto (fun t ↦ eLpNorm (waveProfile t (u t) (v t) - ⇑φ) 2 volume) atTop (𝓝 0)) ∧
    ∃ φ : Lp F 2 (volume : Measure E),
      Tendsto (fun t ↦ eLpNorm (waveProfile (-t) (u t) (-v t) - ⇑φ) 2 volume) atTop (𝓝 0)

/-- **Free waves scatter.** If `|f|_{\dot H^1}` is finite and `v t` is the `L²` derivative of the
free wave `u(t) = cos(tD) f + D⁻¹ sin(tD) g` at every time, then `(u, v)` scatters: both profiles
are constant. -/
theorem waveScattersAtTop_waveCosPropagator_add_waveSinPropagator
    {f g : Lp F 2 (volume : Measure E)} (hf : Lp.eHomogeneousSobolevNorm f 1 ≠ ∞)
    {v : ℝ → Lp F 2 (volume : Measure E)}
    (hv : ∀ t, HasDerivAt (fun s ↦ waveCosPropagator F s f + waveSinPropagator F s g) (v t) t) :
    WaveScattersAtTop (fun t ↦ waveCosPropagator F t f + waveSinPropagator F t g) v := by
  -- A family of functions that is constant up to null sets converges to that constant.
  have key {P : ℝ → E → F} {P₀ : E → F} (hP : ∀ t, P t =ᵐ[volume] P₀) (hP₀ : MemLp P₀ 2 volume) :
      Tendsto (fun t ↦ eLpNorm (P t - ⇑(hP₀.toLp P₀)) 2 volume) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun t ↦ ((eLpNorm_congr_ae ?_).trans eLpNorm_zero).symm
    filter_upwards [hP t, hP₀.coeFn_toLp] with ξ h₁ h₂
    rw [Pi.sub_apply, h₁, h₂, sub_self, Pi.zero_apply]
  exact ⟨⟨_, key (fun t ↦ waveProfile_ae_eq_of_hasDerivAt hf (hv t))
      (memLp_waveProfile_iff.2 hf)⟩,
    ⟨_, key (fun t ↦ waveProfile_neg_ae_eq_of_hasDerivAt hf (hv t))
      (memLp_waveProfile_iff.2 hf)⟩⟩

/-- If the profiles of `(u', v')` at the times `τ t` converge to `φ` and `(u, v)` approaches
`(u', v')` in `\dot H^1 × L²`, then the profiles of `(u, v)` converge to `φ` too. -/
private theorem tendsto_eLpNorm_waveProfile_sub {τ : ℝ → ℝ}
    {u v u' v' : ℝ → Lp F 2 (volume : Measure E)} {φ : Lp F 2 (volume : Measure E)}
    (h : Tendsto (fun t ↦ eLpNorm (waveProfile (τ t) (u' t) (v' t) - ⇑φ) 2 volume) atTop (𝓝 0))
    (hu : Tendsto (fun t ↦ Lp.eHomogeneousSobolevNorm (u t - u' t) 1) atTop (𝓝 0))
    (hv : Tendsto (fun t ↦ ‖v t - v' t‖ₑ) atTop (𝓝 0)) :
    Tendsto (fun t ↦ eLpNorm (waveProfile (τ t) (u t) (v t) - ⇑φ) 2 volume) atTop (𝓝 0) := by
  have hsum := (hu.add hv).add h
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ zero_le)
    fun t ↦ ?_
  calc eLpNorm (waveProfile (τ t) (u t) (v t) - ⇑φ) 2 volume
      = eLpNorm ((waveProfile (τ t) (u t) (v t) - waveProfile (τ t) (u' t) (v' t)) +
          (waveProfile (τ t) (u' t) (v' t) - ⇑φ)) 2 volume := by
        rw [sub_add_sub_cancel]
    _ ≤ eLpNorm (waveProfile (τ t) (u t) (v t) - waveProfile (τ t) (u' t) (v' t)) 2 volume +
          eLpNorm (waveProfile (τ t) (u' t) (v' t) - ⇑φ) 2 volume :=
        eLpNorm_add_le one_le_two
    _ ≤ _ := by
        gcongr
        exact eLpNorm_waveProfile_sub_waveProfile_le _ _ _ _ _

/-- **Scattering is stable under perturbations that vanish in the energy space.** If `(u', v')`
scatters and `|u(t) - u'(t)|_{\dot H^1} → 0` and `‖v(t) - v'(t)‖₂ → 0`, then `(u, v)` scatters,
with the same limiting profiles. In particular, a pair that approaches a free wave with data in
`\dot H^1 × L²` scatters. -/
theorem WaveScattersAtTop.of_tendsto_sub {u v u' v' : ℝ → Lp F 2 (volume : Measure E)}
    (h : WaveScattersAtTop u' v')
    (hu : Tendsto (fun t ↦ Lp.eHomogeneousSobolevNorm (u t - u' t) 1) atTop (𝓝 0))
    (hv : Tendsto (fun t ↦ ‖v t - v' t‖ₑ) atTop (𝓝 0)) : WaveScattersAtTop u v := by
  obtain ⟨⟨φ, hφ⟩, ⟨ψ, hψ⟩⟩ := h
  refine ⟨⟨φ, tendsto_eLpNorm_waveProfile_sub hφ hu hv⟩,
    ⟨ψ, tendsto_eLpNorm_waveProfile_sub (v := fun t ↦ -v t) (v' := fun t ↦ -v' t) hψ hu ?_⟩⟩
  refine hv.congr fun t ↦ ?_
  rw [← neg_sub', eNorm_neg]

end TauCeti
