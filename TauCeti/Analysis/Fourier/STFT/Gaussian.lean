/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic
public import TauCeti.Analysis.Fourier.STFT.Covariance
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Measure.Haar.Prod.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The unit Gaussian window

On a real inner product space `E` of dimension `d`, the unit Gaussian window is
`γ(t) = 2^(d/4) exp(-π ‖t‖²)`. It is the Schwartz Gaussian `exp(-π ‖t‖²)` normalised to have
`L²` norm one, and it is its own Fourier transform.

Completing the square computes its short-time Fourier transform with itself:
`V_γ γ(x, ω) = e(-⟪x, ω⟫ / 2) exp(-π (‖x‖² + ‖ω‖²) / 2)`, where `e(s) = exp(2πis)`. In particular
`V_γ γ` is integrable on phase space and the integral of its modulus is `2^d`. The Gaussian is the
reference window defining Feichtinger's algebra, and this computation shows that the Gaussian
itself belongs to that algebra.

The Gaussian window is even, real and its own Fourier transform. Combined with the covariance of
the short-time Fourier transform, this shows that reflection, conjugation and the Fourier
transform of the signal act on its Gaussian coefficient by volume-preserving changes of variables
of phase space, so they preserve its integrability and its `L¹` norm.

See Gröchenig, *Foundations of Time-Frequency Analysis*, Chapter 3, and Jakobsen,
*On a (no longer) new Segal algebra*, §4.
-/

public section

noncomputable section

open MeasureTheory Complex Module
open scoped InnerProductSpace FourierTransform ComplexConjugate Real SchwartzMap ENNReal

namespace TauCeti.TimeFrequencyAnalysis

section Definition

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit Gaussian window `γ(t) = 2^(d/4) exp(-π ‖t‖²)` on a real inner product space of
dimension `d`, as a complex Schwartz function. Its `L²` norm is one
(`TauCeti.TimeFrequencyAnalysis.norm_toLp_unitGaussian`). -/
def unitGaussian : 𝓢(E, ℂ) :=
  (((2 : ℝ) ^ ((finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) •
    SchwartzMap.gaussian (b := π) (by simpa using Real.pi_pos)

variable {E}

/-- The unit Gaussian window is the real function `t ↦ 2^(d/4) exp(-π ‖t‖²)`. -/
@[simp]
theorem unitGaussian_apply (t : E) :
    unitGaussian E t = ((2 ^ ((finrank ℝ E : ℝ) / 4) * Real.exp (-π * ‖t‖ ^ 2) : ℝ) : ℂ) := by
  simp [unitGaussian, Complex.ofReal_exp]

end Definition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The unit Gaussian window is its own Fourier transform. -/
@[simp]
theorem fourier_unitGaussian : 𝓕 (unitGaussian E) = unitGaussian E := by
  simp [unitGaussian]

/-- The `L²` class of the unit Gaussian window is its own `L²` Fourier transform. -/
theorem fourier_toLp_unitGaussian :
    𝓕 ((unitGaussian E).toLp 2) = (unitGaussian E).toLp 2 := by
  rw [SchwartzMap.toLp_fourier_eq, fourier_unitGaussian]

/-- The two factors `2^(d/4)` of the unit Gaussian multiply to `2^(d/2)`. -/
private theorem two_rpow_div_four_mul_self (a : ℝ) :
    (2 : ℝ) ^ (a / 4) * 2 ^ (a / 4) = 2 ^ (a / 2) := by
  rw [← Real.rpow_add two_pos]
  congr 1
  ring

/-- The constant `2^(d/2)` cancels against `(1/2)^(d/2)`. -/
private theorem two_rpow_mul_inv_rpow (a : ℝ) : (2 : ℝ) ^ a * 2⁻¹ ^ a = 1 := by
  rw [Real.inv_rpow zero_le_two, mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos a).ne']

/-- The ratio `π / (2π)` appearing in the Gaussian `L²` norm and Fourier transform is `1/2`. -/
private theorem pi_div_two_mul_pi : π / (2 * π) = 2⁻¹ := by
  field_simp

/-- The unit Gaussian window has `L²` norm one. -/
@[simp]
theorem norm_toLp_unitGaussian : ‖(unitGaussian E).toLp 2‖ = 1 := by
  have hπ : 0 < ((π : ℝ) : ℂ).re := by simpa using Real.pi_pos
  have hsq := TauCeti.norm_toLp_gaussian_sq (V := E) hπ
  have hsmul : (unitGaussian E).toLp 2 =
      (((2 : ℝ) ^ ((finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) •
        (SchwartzMap.gaussian (V := E) hπ).toLp 2 := by
    rw [unitGaussian, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul,
      SchwartzMap.toLpCLM_apply]
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [hsmul, norm_smul, mul_pow, hsq, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.ofReal_re, sq, two_rpow_div_four_mul_self, pi_div_two_mul_pi,
    two_rpow_mul_inv_rpow]

local notation "γ" => SchwartzMap.toLp (unitGaussian E) 2 (volume : Measure E)

/-- The `L²` class of the unit Gaussian window is nonzero. -/
@[simp]
theorem toLp_unitGaussian_ne_zero : γ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_toLp_unitGaussian]
  exact one_ne_zero

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Completing the square: the product of the Gaussian and its translate by `x` is a Gaussian of
twice the parameter centred at `x / 2`. -/
private theorem unitGaussian_mul_conj_sub (x t : E) :
    unitGaussian E t * conj (unitGaussian E (t - x)) =
      ((2 ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(π / 2) * ‖x‖ ^ 2) : ℝ) : ℂ) *
        cexp (-(2 * π : ℂ) * ‖t - (2 : ℝ)⁻¹ • x‖ ^ 2) := by
  rw [unitGaussian_apply, unitGaussian_apply, Complex.conj_ofReal]
  have he : -π * ‖t‖ ^ 2 + -π * ‖t - x‖ ^ 2 =
      -(π / 2) * ‖x‖ ^ 2 + -(2 * π) * ‖t - (2 : ℝ)⁻¹ • x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real t, norm_smul, real_inner_smul_right,
      Real.norm_of_nonneg (inv_nonneg.2 zero_le_two)]
    ring
  have hexp : cexp (-(2 * π : ℂ) * ‖t - (2 : ℝ)⁻¹ • x‖ ^ 2) =
      (Real.exp (-(2 * π) * ‖t - (2 : ℝ)⁻¹ • x‖ ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [hexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj, mul_mul_mul_comm,
    two_rpow_div_four_mul_self,
    ← Real.exp_add, he, Real.exp_add]
  ring

/-- **The Gaussian coefficient of the Gaussian.** The short-time Fourier transform of the unit
Gaussian window with itself is `e(-⟪x, ω⟫ / 2) exp(-π (‖x‖² + ‖ω‖²) / 2)`. -/
theorem stft_unitGaussian (x ω : E) :
    stft γ γ (x, ω) =
      (Real.fourierChar (-(⟪x, ω⟫_ℝ / 2)) : ℂ) * Real.exp (-(π / 2) * (‖x‖ ^ 2 + ‖ω‖ ^ 2)) := by
  have hrep := (unitGaussian E).coeFn_toLp two_ne_zero volume
  have hrep' := (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae hrep
  have h2π : 0 < (2 * π : ℂ).re := by simp [Real.pi_pos]
  set K : ℂ := ((2 ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(π / 2) * ‖x‖ ^ 2) : ℝ) : ℂ)
  calc stft γ γ (x, ω)
      = 𝓕 (K • fun t ↦ cexp (-(2 * π : ℂ) * ‖t - (2 : ℝ)⁻¹ • x‖ ^ 2)) ω := by
        rw [stft_eq_fourier, Real.fourier_eq, Real.fourier_eq]
        refine integral_congr_ae ?_
        filter_upwards [hrep, hrep'] with t h1 h2
        rw [h1, h2, unitGaussian_mul_conj_sub]
        simp only [K, Pi.smul_apply, smul_eq_mul]
    _ = K * (Real.fourierChar (-⟪(2 : ℝ)⁻¹ • x, ω⟫_ℝ) •
          ((π / (2 * π) : ℂ) ^ (finrank ℝ E / 2 : ℂ) *
            cexp (-π ^ 2 * ‖ω‖ ^ 2 / (2 * π)))) := by
        rw [Real.fourier_const_smul, Pi.smul_apply,
          TauCeti.fourier_comp_sub_const (fun s : E ↦ cexp (-(2 * π : ℂ) * ‖s‖ ^ 2)),
          fourier_gaussian_innerProductSpace h2π, smul_eq_mul]
    _ = _ := by
        have h1 : ((π : ℂ) / (2 * π)) ^ ((finrank ℝ E : ℂ) / 2) =
            (((2 : ℝ)⁻¹ ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cpow (inv_nonneg.2 zero_le_two)]
          congr 1
          · exact_mod_cast pi_div_two_mul_pi
          · rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
        have h2 : cexp (-π ^ 2 * ‖ω‖ ^ 2 / (2 * π)) = (Real.exp (-(π / 2) * ‖ω‖ ^ 2) : ℂ) := by
          rw [Complex.ofReal_exp]
          congr 1
          push_cast
          field_simp
        have h3 : (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(π / 2) * ‖x‖ ^ 2) *
            ((2 : ℝ)⁻¹ ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(π / 2) * ‖ω‖ ^ 2)) =
              Real.exp (-(π / 2) * (‖x‖ ^ 2 + ‖ω‖ ^ 2)) := by
          rw [mul_mul_mul_comm, two_rpow_mul_inv_rpow, one_mul, ← Real.exp_add, ← mul_add]
        rw [h1, h2, real_inner_smul_left, show -((2 : ℝ)⁻¹ * ⟪x, ω⟫_ℝ) = -(⟪x, ω⟫_ℝ / 2) by ring,
          ← h3, Circle.smul_def, smul_eq_mul]
        simp only [K]
        push_cast
        ring

/-- The modulus of the Gaussian coefficient is the phase-space Gaussian
`exp(-π (‖x‖² + ‖ω‖²) / 2)`. -/
theorem norm_stft_unitGaussian (x ω : E) :
    ‖stft γ γ (x, ω)‖ = Real.exp (-(π / 2) * (‖x‖ ^ 2 + ‖ω‖ ^ 2)) := by
  rw [stft_unitGaussian, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The modulus of the Gaussian coefficient splits as a product over the two phase-space
coordinates, each factor being the modulus of the Schwartz Gaussian of parameter `π / 2`. -/
private theorem norm_stft_unitGaussian_eq_mul (z : E × E) :
    ‖stft γ γ z‖ = Real.exp (-(π / 2) * ‖z.1‖ ^ 2) * Real.exp (-(π / 2) * ‖z.2‖ ^ 2) := by
  rw [norm_stft_unitGaussian, ← Real.exp_add, mul_add]

/-- The Gaussian coefficient is integrable on phase space. -/
theorem integrable_stft_unitGaussian : Integrable (stft γ γ) := by
  have hb : 0 < ((π / 2 : ℝ) : ℂ).re := by simp [Real.pi_pos]
  have hg : Integrable fun x : E ↦ Real.exp (-(π / 2) * ‖x‖ ^ 2) := by
    simpa only [SchwartzMap.norm_gaussian_apply, ofReal_re] using
      ((SchwartzMap.gaussian (V := E) hb).integrable (μ := volume)).norm
  refine (integrable_norm_iff (continuous_stft γ γ).aestronglyMeasurable).1 ?_
  simp_rw [norm_stft_unitGaussian_eq_mul]
  rw [Measure.volume_eq_prod]
  exact hg.mul_prod hg

/-- The modulus of the Gaussian coefficient has integral `2^d` over phase space. -/
theorem integral_norm_stft_unitGaussian : ∫ z, ‖stft γ γ z‖ = 2 ^ finrank ℝ E := by
  simp_rw [norm_stft_unitGaussian_eq_mul]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : E ↦ Real.exp (-(π / 2) * ‖x‖ ^ 2))
    (fun ω : E ↦ Real.exp (-(π / 2) * ‖ω‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    show π / (π / 2) = 2 by field_simp,
    ← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]

/-! ### Symmetries of the unit Gaussian window -/

section Symmetry

variable {p : ℝ≥0∞}

/-- The unit Gaussian window is even. -/
@[simp]
theorem negLpₗᵢ_toLp_unitGaussian [Fact (1 ≤ p)] :
    negLpₗᵢ ℂ ((unitGaussian E).toLp p (volume : Measure E)) = (unitGaussian E).toLp p := by
  have hneg : QuasiMeasurePreserving (Neg.neg : E → E) volume volume :=
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving
  have hγ := (unitGaussian E).coeFn_toLp (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' volume
  refine Lp.ext ?_
  filter_upwards [coeFn_negLpₗᵢ (𝕜 := ℂ) ((unitGaussian E).toLp p), hneg.ae_eq_comp hγ, hγ]
    with t h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃, unitGaussian_apply, unitGaussian_apply, norm_neg]

/-- The unit Gaussian window is real. -/
@[simp]
theorem star_toLp_unitGaussian :
    star ((unitGaussian E).toLp p (volume : Measure E)) = (unitGaussian E).toLp p := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [SchwartzMap.toLp_zero, star_zero]
  exact Lp.star_eq_self_of_ae_eq_ofReal
    (u := fun t : E ↦ 2 ^ ((finrank ℝ E : ℝ) / 4) * Real.exp (-π * ‖t‖ ^ 2))
    (((unitGaussian E).coeFn_toLp hp volume).trans (.of_forall fun t ↦ unitGaussian_apply t))

end Symmetry

/-- Reflection of the signal reflects its Gaussian coefficient. -/
theorem stft_unitGaussian_negLpₗᵢ (f : Lp ℂ 2 (volume : Measure E)) (z : E × E) :
    stft γ (negLpₗᵢ ℂ f) z = stft γ f (-z) := by
  rw [stft_negLpₗᵢ, negLpₗᵢ_toLp_unitGaussian]

/-- Conjugating the signal conjugates its Gaussian coefficient and reflects the frequency. -/
theorem stft_unitGaussian_star (f : Lp ℂ 2 (volume : Measure E)) (z : E × E) :
    stft γ (star f) z = conj (stft γ f (z.1, -z.2)) := by
  rw [stft_star, star_toLp_unitGaussian]

/-- The Fourier transform of the signal rotates its Gaussian coefficient in modulus:
`|V_γ f̂(x, ω)| = |V_γ f(-ω, x)|`. -/
theorem norm_stft_unitGaussian_fourier (f : Lp ℂ 2 (volume : Measure E)) (z : E × E) :
    ‖stft γ (𝓕 f) z‖ = ‖stft γ f (-z.2, z.1)‖ := by
  rw [← fourier_toLp_unitGaussian, stft_fourier, norm_mul, Circle.norm_coe, one_mul,
    fourier_toLp_unitGaussian]

/-- If `|V_γ f'|` is `|V_γ f|` composed with a volume-preserving map of phase space, then `V_γ f'`
is integrable if and only if `V_γ f` is. -/
private theorem integrable_stft_iff_of_norm_eq {e : E × E → E × E}
    (he : MeasurePreserving e volume volume) {f' f : Lp ℂ 2 (volume : Measure E)}
    (h : ∀ z, ‖stft γ f' z‖ = ‖stft γ f (e z)‖) :
    Integrable (stft γ f') ↔ Integrable (stft γ f) := by
  rw [← integrable_norm_iff (continuous_stft _ _).aestronglyMeasurable,
    ← integrable_norm_iff (continuous_stft _ _).aestronglyMeasurable]
  exact (integrable_congr (.of_forall h)).trans
    (he.integrable_comp (continuous_stft γ f).norm.aestronglyMeasurable)

/-- If `|V_γ f'|` is `|V_γ f|` composed with a volume-preserving map of phase space, then the two
coefficients have the same `L¹` norm. -/
private theorem integral_norm_stft_eq_of_norm_eq {e : E × E → E × E}
    (he : MeasurePreserving e volume volume) {f' f : Lp ℂ 2 (volume : Measure E)}
    (h : ∀ z, ‖stft γ f' z‖ = ‖stft γ f (e z)‖) :
    ∫ z, ‖stft γ f' z‖ = ∫ z, ‖stft γ f z‖ := by
  simp only [h]
  have hm : AEStronglyMeasurable (fun z ↦ ‖stft γ f z‖) (volume.map e) := by
    rw [he.map_eq]
    exact (continuous_stft γ f).norm.aestronglyMeasurable
  rw [← integral_map he.aemeasurable hm, he.map_eq]

/-- The reflection `(x, ω) ↦ (x, -ω)` of the frequency variable preserves volume. -/
private theorem measurePreserving_map_id_neg :
    MeasurePreserving (Prod.map id Neg.neg : E × E → E × E) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)

/-- The quarter turn `(x, ω) ↦ (-ω, x)` of phase space preserves volume. -/
private theorem measurePreserving_quarterTurn :
    MeasurePreserving (fun z : E × E ↦ (-z.2, z.1)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact ((Measure.measurePreserving_neg volume).prod (MeasurePreserving.id volume)).comp
    Measure.measurePreserving_swap

/-- Reflecting the signal preserves integrability of its Gaussian coefficient. -/
@[simp]
theorem integrable_stft_unitGaussian_negLpₗᵢ_iff {f : Lp ℂ 2 (volume : Measure E)} :
    Integrable (stft γ (negLpₗᵢ ℂ f)) ↔ Integrable (stft γ f) := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  exact integrable_stft_iff_of_norm_eq (Measure.measurePreserving_neg volume) fun z ↦ by
    rw [stft_unitGaussian_negLpₗᵢ]

/-- Conjugating the signal preserves integrability of its Gaussian coefficient. -/
@[simp]
theorem integrable_stft_unitGaussian_star_iff {f : Lp ℂ 2 (volume : Measure E)} :
    Integrable (stft γ (star f)) ↔ Integrable (stft γ f) :=
  integrable_stft_iff_of_norm_eq measurePreserving_map_id_neg fun z ↦ by
    rw [stft_unitGaussian_star, Complex.norm_conj, Prod.map_apply, id]

/-- Taking the Fourier transform of the signal preserves integrability of its Gaussian
coefficient. -/
@[simp]
theorem integrable_stft_unitGaussian_fourier_iff {f : Lp ℂ 2 (volume : Measure E)} :
    Integrable (stft γ (𝓕 f)) ↔ Integrable (stft γ f) :=
  integrable_stft_iff_of_norm_eq measurePreserving_quarterTurn (norm_stft_unitGaussian_fourier f)

/-- Taking the inverse Fourier transform of the signal preserves integrability of its Gaussian
coefficient. -/
@[simp]
theorem integrable_stft_unitGaussian_fourierInv_iff {f : Lp ℂ 2 (volume : Measure E)} :
    Integrable (stft γ (𝓕⁻ f)) ↔ Integrable (stft γ f) := by
  rw [← integrable_stft_unitGaussian_fourier_iff, FourierTransform.fourier_fourierInv_eq]

/-- Reflecting the signal preserves the `L¹` norm of its Gaussian coefficient. -/
theorem integral_norm_stft_unitGaussian_negLpₗᵢ (f : Lp ℂ 2 (volume : Measure E)) :
    ∫ z, ‖stft γ (negLpₗᵢ ℂ f) z‖ = ∫ z, ‖stft γ f z‖ := by
  have : (volume : Measure (E × E)).IsNegInvariant := isNegInvariant_volume_prod
  exact integral_norm_stft_eq_of_norm_eq (Measure.measurePreserving_neg volume) fun z ↦ by
    rw [stft_unitGaussian_negLpₗᵢ]

/-- Conjugating the signal preserves the `L¹` norm of its Gaussian coefficient. -/
theorem integral_norm_stft_unitGaussian_star (f : Lp ℂ 2 (volume : Measure E)) :
    ∫ z, ‖stft γ (star f) z‖ = ∫ z, ‖stft γ f z‖ :=
  integral_norm_stft_eq_of_norm_eq measurePreserving_map_id_neg fun z ↦ by
    rw [stft_unitGaussian_star, Complex.norm_conj, Prod.map_apply, id]

/-- Taking the Fourier transform of the signal preserves the `L¹` norm of its Gaussian
coefficient. -/
theorem integral_norm_stft_unitGaussian_fourier (f : Lp ℂ 2 (volume : Measure E)) :
    ∫ z, ‖stft γ (𝓕 f) z‖ = ∫ z, ‖stft γ f z‖ :=
  integral_norm_stft_eq_of_norm_eq measurePreserving_quarterTurn (norm_stft_unitGaussian_fourier f)

end TauCeti.TimeFrequencyAnalysis
