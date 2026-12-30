/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.SpecialFunctions.Gaussian.Covariance
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.Gaussian.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.Bilinear

/-!
# Fourier transforms of Gaussians

On a finite-dimensional real inner product space `E` of dimension `n`, the Gaussian
`x ↦ exp (π i τ ‖x‖²)` with `0 < im τ` is the case `b = -π i τ` of the Gaussian
`x ↦ exp (-b ‖x‖²)`, `0 < re b`, whose Fourier transform Mathlib's
`fourier_gaussian_innerProductSpace` computes, and which is a Schwartz function
(`SchwartzMap.gaussian`). Summed over a lattice, these Gaussians give its theta series. In the
shape used for the inversion law of theta series,

`𝓕 (x ↦ exp (π i τ ‖x‖²)) y = (τ / i) ^ (-n / 2) * exp (π i (-1 / τ) ‖y‖²)`,

with the complex power `cpow`, and for even `n = 2k` the factor is the integer power
`((-i) ^ k * τ ^ k)⁻¹`.

Damping the Fourier transform of an integrable `f` by the Gaussian `e^{−‖w‖²/c}`, `c > 0`, and
transforming back gives the convolution of `f` with the Gaussian `(π c)^{n/2} e^{−π² c ‖v‖²}`.
As `c → ∞` these convolutions converge to `f` at its points of continuity, by Mathlib's
`Real.tendsto_integral_gaussian_smul'`.

With different complex rates along the vectors of an orthonormal basis `v`, the Gaussian
`exp (-∑ βᵢ ⟪vᵢ, x⟫²)`, `re βᵢ > 0`, is a product of one-dimensional Gaussians in the coordinates
of `v`, and its Fourier transform is the product of their transforms (Mathlib's
`GaussianFourier.integral_cexp_neg_sum_mul_add` in the coordinates `ℝ^ι`, transported by the
measure-preserving map `v.repr`). Rates with small positive real part damp the oscillating
Gaussian `exp (i t ⟪Q x, x⟫ / 2)` of a symmetric operator `Q` diagonal in `v`.

The Gaussian covariance `ρ exp (-(‖x‖ / α)²)` (`TauCeti.gaussianCovariance`) has, for `α > 0`, the
Fourier transform `ρ (√π α)^n exp (-(π α ‖ξ‖)²)`; when `ρ ≥ 0` this is the spectral density of the
covariance.

## Main declarations

* `TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul`: the Fourier transform of
  `x ↦ exp (π i τ ‖x‖²)`, with the factor `(τ / i) ^ (-n / 2)`.
* `TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul_of_finrank_eq`: the same in even rank `2k`, with
  the factor `((-i) ^ k * τ ^ k)⁻¹`.
* `TauCeti.integrable_fourier_mul_gaussian`: for `c > 0`, the Gaussian-damped transform
  `w ↦ 𝓕 f w · e^{−‖w‖²/c}` is integrable.
* `TauCeti.fourierInv_fourier_mul_gaussian`: Gaussian damping on the Fourier side is convolution
  with a Gaussian.
* `TauCeti.tendsto_fourierInv_fourier_mul_gaussian`: as the damping is removed, these
  convolutions converge to `f` at each point of continuity, with no integrability of `𝓕 f`.
* `OrthonormalBasis.integrable_cexp_neg_sum_mul_inner_sq` and
  `OrthonormalBasis.fourier_cexp_neg_sum_mul_inner_sq`: the Gaussian `exp (-∑ βᵢ ⟪vᵢ, x⟫²)` with
  complex rates `re βᵢ > 0` along an orthonormal basis `v` is integrable, and its Fourier transform
  is `∏ᵢ (π / βᵢ) ^ (1 / 2) exp (-π² ⟪vᵢ, ξ⟫² / βᵢ)`.
* `OrthonormalBasis.integral_cexp_neg_sum_mul_inner_sq_mul`: its pairing with a Schwartz function,
  moved to the Fourier side.
* `TauCeti.norm_pi_div_cpow_mul_cexp_le`: each one-dimensional factor
  `(π / b) ^ (1 / 2) exp (-π² y² / b)` of that transform is bounded by `(π / |im b|) ^ (1 / 2)`
  when `re b ≥ 0`, uniformly as `re b → 0`.
* `TauCeti.integral_cexp_neg_mul_I_mul_cexp_sub_sq`: the Fourier integral over `ℝ` of
  `exp (i θ A - θ² B / 2)` is `2π` times the Gaussian density of mean `A` and variance `B`.
* `TauCeti.fourier_gaussianCovariance`: the Fourier transform of the Gaussian covariance
  `ρ exp (-(‖x‖ / α)²)`, `α > 0`, is `ρ (√π α)^n exp (-(π α ‖ξ‖)²)`.

The damping identity and its proof follow `MSSS/RandomFields/SpaceTime.lean` of B. Braams,
`lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>).

## References

* J.-P. Serre, *A Course in Arithmetic*, Ch. VII §6.
* F. Lavancier, J. Møller and E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. Ser. B 77 (2015), 853–877, Table 2, p. 863 (the Gaussian covariance
  and its spectral density).
-/

public section

open Complex Filter Module MeasureTheory Topology
open scoped Real FourierTransform RealInnerProductSpace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti

/-- **The Fourier transform of the Gaussian `x ↦ exp (π i τ ‖x‖²)`**: for `0 < im τ` and
`n = finrank ℝ E`,
`𝓕 (x ↦ exp (π i τ ‖x‖²)) y = (τ / i) ^ (-n / 2) * exp (π i (-1 / τ) ‖y‖²)`,
with the principal branch of the complex power; `τ / i` lies in the right half-plane. -/
theorem fourier_cexp_pi_mul_I_mul_norm_sq_mul {τ : ℂ} (hτ : 0 < τ.im) (y : E) :
    𝓕 (fun x : E ↦ cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ)) y =
      (τ / I) ^ (-(finrank ℝ E : ℂ) / 2) * cexp (π * I * (‖y‖ ^ 2 : ℝ) * (-1 / τ)) := by
  have hb : 0 < (-(π * I * τ)).re := by simpa using mul_pos Real.pi_pos hτ
  have hτ₀ : τ ≠ 0 := by rintro rfl; simp at hτ
  have hfun : (fun x : E ↦ cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ)) =
      fun x : E ↦ cexp (-(-(π * I * τ)) * ‖x‖ ^ 2) := by
    ext x
    push_cast
    ring_nf
  -- `τ / i` has positive real part, so it is off the branch cut of `cpow`.
  have harg : (τ / I).arg ≠ π := by
    rw [Ne, arg_eq_pi_iff, not_and_or, not_lt]
    left
    simpa [div_I] using hτ.le
  have hpow : π / -(π * I * τ) = (τ / I)⁻¹ := by
    field_simp
    ring_nf
    simp [I_sq]
  rw [hfun, fourier_gaussian_innerProductSpace hb, hpow, inv_cpow _ _ harg, neg_div, cpow_neg]
  congr 2
  field_simp
  ring_nf
  simp [I_sq]

/-- **The Fourier transform of the Gaussian `x ↦ exp (π i τ ‖x‖²)` in even rank**: if
`finrank ℝ E = 2 * k` and `0 < im τ`, then
`𝓕 (x ↦ exp (π i τ ‖x‖²)) y = ((-i) ^ k * τ ^ k)⁻¹ * exp (π i (-1 / τ) ‖y‖²)`. -/
theorem fourier_cexp_pi_mul_I_mul_norm_sq_mul_of_finrank_eq {k : ℕ}
    (hk : finrank ℝ E = 2 * k) {τ : ℂ} (hτ : 0 < τ.im) (y : E) :
    𝓕 (fun x : E ↦ cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ)) y =
      ((-I) ^ k * τ ^ k)⁻¹ * cexp (π * I * (‖y‖ ^ 2 : ℝ) * (-1 / τ)) := by
  have hexp : -(finrank ℝ E : ℂ) / 2 = -(k : ℂ) := by
    rw [hk]
    push_cast
    ring
  rw [fourier_cexp_pi_mul_I_mul_norm_sq_mul hτ, hexp, cpow_neg, cpow_natCast, ← mul_pow, div_I]
  congr 2
  ring

/-- For `c > 0`, the Gaussian-damped transform `w ↦ 𝓕 f w · e^{−‖w‖²/c}` is integrable: `𝓕 f` is
bounded by `∫ ‖f‖` and the Gaussian is integrable (for non-integrable `f`, `𝓕 f = 0`). -/
theorem integrable_fourier_mul_gaussian (f : E → ℂ) {c : ℝ} (hc : 0 < c) :
    Integrable fun w ↦ 𝓕 f w * cexp ((-c⁻¹ * ‖w‖ ^ 2 : ℝ) : ℂ) := by
  by_cases hf : Integrable f
  · have hgauss : Integrable fun w : E ↦ cexp ((-c⁻¹ * ‖w‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [zero_mul, add_zero, ofReal_mul, ofReal_neg, ofReal_pow, neg_mul] using
        GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := ((c⁻¹ : ℝ) : ℂ))
          (by simpa using hc) 0 0
    exact hgauss.bdd_mul hf.continuous_fourier.aestronglyMeasurable
      (ae_of_all _ fun w ↦ Real.norm_fourier_le_integral_norm f w)
  · simp [Real.fourier_eq_zero_of_not_integrable hf]

/-- **Gaussian damping on the Fourier side**: for integrable `f` and `c > 0`, the inverse Fourier
transform of `w ↦ 𝓕 f w · e^{−‖w‖²/c}` is the convolution of `f` with the Gaussian
`(π c)^{n/2} e^{−π² c ‖v‖²}`, where `n = finrank ℝ E`. -/
theorem fourierInv_fourier_mul_gaussian {f : E → ℂ} (hf : Integrable f) {c : ℝ} (hc : 0 < c)
    (v : E) :
    𝓕⁻ (fun w ↦ 𝓕 f w * cexp ((-c⁻¹ * ‖w‖ ^ 2 : ℝ) : ℂ)) v =
      ∫ w : E, ((π * c : ℂ) ^ (finrank ℝ E / 2 : ℂ) * cexp (-π ^ 2 * c * ‖v - w‖ ^ 2)) • f w := by
  have hb : 0 < ((c⁻¹ : ℝ) : ℂ).re := by simpa only [ofReal_re] using inv_pos.mpr hc
  let g (w : E) := cexp (-(c⁻¹ : ℝ) * ‖w‖ ^ 2 + 2 * π * I * ⟪v, w⟫)
  have hg : Integrable g := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb _ _
  calc
    _ = ∫ w, g w * 𝓕 f w := by
      rw [Real.fourierInv_eq']
      congr 1
      funext w
      simp only [g, smul_eq_mul, exp_add, real_inner_comm w v]
      push_cast
      ring_nf
    _ = ∫ w, 𝓕 g w * f w := by
      have hL : Continuous fun p : E × E ↦ (innerₗ E) p.1 p.2 := by
        simp only [innerₗ_apply_apply]
        fun_prop
      have h := (VectorFourier.integral_fourierIntegral_smul_eq_flip
        Real.continuous_fourierChar hL hg hf).symm
      rw [flip_innerₗ] at h
      exact h
    _ = _ := by
      apply integral_congr_ae <| ae_of_all _ fun w ↦ ?_
      simp only [g, smul_eq_mul]
      rw [fourier_gaussian_innerProductSpace' hb]
      simp only [ofReal_inv, div_inv_eq_mul, neg_mul]
      ring_nf

/-- **Gaussian damping recovers `f` at its points of continuity**: for integrable `f` continuous
at `v`, the inverse Fourier transform of `w ↦ 𝓕 f w · e^{−‖w‖²/c}` tends to `f v` as `c → ∞`.
Unlike Mathlib's `Real.tendsto_integral_gaussian_smul`, this does not assume that `𝓕 f` is
integrable. -/
theorem tendsto_fourierInv_fourier_mul_gaussian {f : E → ℂ} (hf : Integrable f) {v : E}
    (hv : ContinuousAt f v) :
    Tendsto (fun c : ℝ ↦ 𝓕⁻ (fun w ↦ 𝓕 f w * cexp ((-c⁻¹ * ‖w‖ ^ 2 : ℝ) : ℂ)) v) atTop
      (𝓝 (f v)) :=
  (Real.tendsto_integral_gaussian_smul' hf hv).congr' <|
    (eventually_gt_atTop 0).mono fun _ hc ↦ (fourierInv_fourier_mul_gaussian hf hc v).symm

/-- **The Fourier transform of the Gaussian covariance**: for `α > 0`, the Fourier transform of
the Gaussian covariance `ρ exp (-(‖x‖ / α)²)` on a real inner product space of dimension `n` is
`ρ (√π α)^n exp (-(π α ‖ξ‖)²)`; for `ρ ≥ 0` this is the Gaussian spectral density. -/
theorem fourier_gaussianCovariance (ρ : ℝ) {α : ℝ} (hα : 0 < α) (ξ : E) :
    𝓕 (gaussianCovariance ρ α : E → ℂ) ξ =
      ρ * (√π * α) ^ finrank ℝ E * Real.exp (-(π * α * ‖ξ‖) ^ 2) := by
  set b : ℝ := α⁻¹ ^ 2
  have hb : 0 < (b : ℂ).re := by
    rw [ofReal_re]
    positivity
  -- The Gaussian covariance is `ρ` times Mathlib's Gaussian `exp (-b ‖x‖²)`, `b = α⁻²`.
  have hfun : gaussianCovariance ρ α = (ρ : ℂ) • fun v : E ↦ cexp (-b * ‖v‖ ^ 2) := by
    funext v
    rw [gaussianCovariance_def, ofReal_exp, Pi.smul_apply, smul_eq_mul]
    congr 2
    push_cast [b]
    ring
  -- `(π / b) ^ (n / 2) = (√π α) ^ n`, as complex and real powers of a positive real.
  have hpow : ((π : ℂ) / b) ^ (finrank ℝ E / 2 : ℂ) =
      ((√π * α) ^ finrank ℝ E : ℝ) := by
    have hπb : (π : ℂ) / b = ((√π * α) ^ 2 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      push_cast [b]
      field_simp
    have hd : (finrank ℝ E / 2 : ℂ) = ((finrank ℝ E / 2 : ℝ) : ℂ) := by simp
    rw [hπb, hd, ← ofReal_cpow (by positivity),
      Real.rpow_div_two_eq_sqrt _ (by positivity), Real.sqrt_sq (by positivity),
      Real.rpow_natCast]
  rw [hfun, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    fourier_gaussian_innerProductSpace hb, hpow, ofReal_exp, mul_assoc]
  push_cast
  congr 3
  push_cast [b]
  field_simp

/-- **Fourier inversion for the Gaussian density.** The integral of
`exp (-i x θ) exp (i θ A - θ² B / 2)` over `θ ∈ ℝ` is `2π` times the value at `x` of the Gaussian
density of mean `A` and variance `B`. For `B ≤ 0` both sides are `0`. -/
theorem integral_cexp_neg_mul_I_mul_cexp_sub_sq (A B x : ℝ) :
    ∫ θ : ℝ, cexp (-(x * θ * I)) * cexp (θ * A * I - θ ^ 2 * B / 2) =
      2 * π * (Real.exp (-((A - x) ^ 2 / (2 * B))) / √(2 * π * B) : ℝ) := by
  rcases le_or_gt B 0 with hB | hB
  · -- The integrand has modulus at least one, so it is not integrable on the line.
    have hint : ¬ Integrable fun θ : ℝ ↦
        cexp (-(x * θ * I)) * cexp (θ * A * I - θ ^ 2 * B / 2) := fun h ↦ by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) := h.mono (by fun_prop) (.of_forall fun θ ↦ by
        have hphase : ‖cexp (-(x * θ * I))‖ = 1 := by simp [Complex.norm_exp]
        rw [norm_mul, hphase, one_mul, norm_exp_ofReal_mul_I_sub_sq_mul_div_two, norm_one]
        exact Real.one_le_exp (by nlinarith [sq_nonneg θ]))
      have := ((integrable_const_iff.1 h1).resolve_left one_ne_zero).measure_univ_lt_top
      simp at this
    have hsqrt : √(2 * π * B) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hB)
    simp [integral_undef hint, hsqrt]
  have hb : 0 < ((B / 2 : ℝ) : ℂ).re := by simpa using hB
  have h := fourierIntegral_gaussian hb ((A - x : ℝ) : ℂ)
  have hsqrt : √(π / (B / 2)) = 2 * π / √(2 * π * B) := by
    rw [show π / (B / 2) = (2 * π) ^ 2 / (2 * π * B) by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]
  have hroot : ((π / (B / 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ)) = ((2 * π / √(2 * π * B) : ℝ) : ℂ) := by
    rw [← hsqrt, Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    norm_num
  rw [hroot] at h
  calc _ = ∫ θ : ℝ, cexp (I * ((A - x : ℝ) : ℂ) * θ) * cexp (-((B / 2 : ℝ) : ℂ) * θ ^ 2) := by
        refine integral_congr_ae (.of_forall fun θ ↦ ?_)
        simp only [← Complex.exp_add]
        congr 1
        push_cast
        ring
    _ = _ := by
        rw [h, show -((A - x : ℝ) : ℂ) ^ 2 / (4 * ((B / 2 : ℝ) : ℂ)) =
          ((-((A - x) ^ 2 / (2 * B)) : ℝ) : ℂ) by push_cast; field_simp; ring, ← ofReal_exp]
        push_cast
        ring

section Anisotropic

variable {ι : Type*} [Fintype ι]

/-- The Gaussian `x ↦ exp (-∑ βᵢ ⟪vᵢ, x⟫²)` with complex rates of positive real part along an
orthonormal basis `v` is integrable. -/
theorem _root_.OrthonormalBasis.integrable_cexp_neg_sum_mul_inner_sq (v : OrthonormalBasis ι ℝ E)
    {β : ι → ℂ} (hβ : ∀ i, 0 < (β i).re) :
    Integrable fun x : E ↦ cexp (-∑ i, β i * (⟪v i, x⟫ : ℂ) ^ 2) := by
  -- The exponent is the bilinear form `B x y = ∑ βᵢ ⟪vᵢ, x⟫ ⟪vᵢ, y⟫` on the diagonal.
  let B : E →ₗ[ℝ] E →ₗ[ℝ] ℂ := LinearMap.mk₂ ℝ (fun x y ↦ ∑ i, β i * ⟪v i, x⟫ * ⟪v i, y⟫)
    (fun _ _ _ ↦ by
      simp only [inner_add_right, ofReal_add, mul_add, add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [inner_smul_right, ofReal_mul, Finset.smul_sum, real_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun _ _ _ ↦ by simp only [inner_add_right, ofReal_add, mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [inner_smul_right, ofReal_mul, Finset.smul_sum, real_smul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hB (x : E) (hx : x ≠ 0) : 0 < (B x x).re := by
    obtain ⟨j, hj⟩ : ∃ j, ⟪v j, x⟫ ≠ 0 := by
      by_contra! h
      exact hx (by rw [← v.sum_repr' x]; simp [h])
    simp only [B, LinearMap.mk₂_apply, re_sum]
    refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · norm_cast
      simpa [mul_assoc] using mul_nonneg (hβ i).le (mul_self_nonneg ⟪v i, x⟫)
    · norm_cast
      simpa [mul_assoc] using mul_pos (hβ j) (mul_self_pos.mpr hj)
  simpa [B, sq, mul_assoc] using integrable_cexp_neg_bilinear volume B hB

/-- **The Fourier transform of an anisotropic complex Gaussian.** For an orthonormal basis `v`
and complex rates `βᵢ` of positive real part,
`𝓕 (x ↦ exp (-∑ βᵢ ⟪vᵢ, x⟫²)) ξ = ∏ᵢ (π / βᵢ) ^ (1 / 2) exp (-π² ⟪vᵢ, ξ⟫² / βᵢ)`,
with the principal branch of the square root. -/
theorem _root_.OrthonormalBasis.fourier_cexp_neg_sum_mul_inner_sq (v : OrthonormalBasis ι ℝ E)
    {β : ι → ℂ} (hβ : ∀ i, 0 < (β i).re) (ξ : E) :
    𝓕 (fun x : E ↦ cexp (-∑ i, β i * (⟪v i, x⟫ : ℂ) ^ 2)) ξ =
      ∏ i, (π / β i) ^ (1 / 2 : ℂ) * cexp (-π ^ 2 * (⟪v i, ξ⟫ : ℂ) ^ 2 / β i) := by
  -- Pass to the coordinates `y = v.repr x ∈ ℝ^ι`, where `⟪vᵢ, x⟫ = yᵢ`.
  rw [Real.fourier_eq',
    ← v.measurePreserving_repr_symm.integral_comp v.repr.symm.toHomeomorph.measurableEmbedding,
    ← (PiLp.volume_preserving_toLp ι).integral_comp (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have hc (y : ι → ℝ) (i : ι) : ⟪v i, v.repr.symm (WithLp.toLp 2 y)⟫ = y i := by
    rw [← v.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  have hin (y : ι → ℝ) : ⟪v.repr.symm (WithLp.toLp 2 y), ξ⟫ = ∑ i, y i * ⟪v i, ξ⟫ := by
    rw [← v.sum_inner_mul_inner]
    congr 1 with i
    rw [real_inner_comm, hc]
  convert GaussianFourier.integral_cexp_neg_sum_mul_add hβ
    (fun i ↦ -2 * π * I * ⟪v i, ξ⟫) using 1
  · congr 1 with y
    rw [smul_eq_mul, ← Complex.exp_add, hin]
    simp only [hc]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · congr 1 with i
    congr 2
    have hβ0 : β i ≠ 0 := fun h ↦ by simpa [h] using hβ i
    field_simp
    linear_combination -4 * (⟪v i, ξ⟫ : ℂ) ^ 2 * I_sq

/-- **Pairing an anisotropic complex Gaussian with a Schwartz function.** For an orthonormal basis
`v`, complex rates `βᵢ` of positive real part and a Schwartz function `a`,
`∫ exp (-∑ βᵢ ⟪vᵢ, x⟫²) a(x) dx = ∫ ∏ᵢ (π / βᵢ) ^ (1 / 2) exp (-π² ⟪vᵢ, ξ⟫² / βᵢ) 𝓕 a (ξ) dξ`. -/
theorem _root_.OrthonormalBasis.integral_cexp_neg_sum_mul_inner_sq_mul (v : OrthonormalBasis ι ℝ E)
    {β : ι → ℂ} (hβ : ∀ i, 0 < (β i).re) (a : 𝓢(E, ℂ)) :
    ∫ x, cexp (-∑ i, β i * (⟪v i, x⟫ : ℂ) ^ 2) * a x =
      ∫ ξ, (∏ i, (π / β i) ^ (1 / 2 : ℂ) * cexp (-π ^ 2 * (⟪v i, ξ⟫ : ℂ) ^ 2 / β i)) *
        𝓕 (a : E → ℂ) ξ := by
  rw [(v.integrable_cexp_neg_sum_mul_inner_sq hβ).integral_mul_eq_integral_fourierInv_mul_fourier]
  congr 1 with ξ
  rw [Real.fourierInv_eq_fourier_neg, v.fourier_cexp_neg_sum_mul_inner_sq hβ]
  simp [inner_neg_right]

end Anisotropic

/-- A one-dimensional factor `(π / b) ^ (1 / 2) exp (-π² y² / b)` of the Fourier transform of a
complex Gaussian is bounded by `(π / |im b|) ^ (1 / 2)` as long as `re b ≥ 0` and `im b ≠ 0`. -/
theorem norm_pi_div_cpow_mul_cexp_le {b : ℂ} (hb : 0 ≤ b.re) (him : b.im ≠ 0) (y : ℝ) :
    ‖(π / b) ^ (1 / 2 : ℂ) * cexp (-π ^ 2 * (y : ℂ) ^ 2 / b)‖ ≤ (π / |b.im|) ^ (1 / 2 : ℝ) := by
  -- `norm_cpow_real` needs the exponent written as the cast of a real number.
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [norm_mul, hhalf, norm_cpow_real, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)).trans (mul_one _).le
  · gcongr
    exact abs_im_le_norm b
  · rw [Complex.norm_exp, Real.exp_le_one_iff, div_re]
    have h : (-(π : ℂ) ^ 2 * (y : ℂ) ^ 2) = ((-π ^ 2 * y ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (π * y)]) hb) (normSq_nonneg b)

end TauCeti
