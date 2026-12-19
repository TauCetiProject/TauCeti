/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.InnerProductSpace.Symmetric.Signature
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Fresnel integrals with a quadratic phase

Let `Q` be an invertible self-adjoint operator on a finite-dimensional real inner product space `E`
of dimension `d`, and `a` a Schwartz function. For `t > 0` the oscillatory integral with the
quadratic phase `t ⟪Q x, x⟫ / 2` is computed exactly on the Fourier side
(`TauCeti.integral_cexp_inner_mul_eq`):

`∫ exp (i t ⟪Q x, x⟫ / 2) a(x) dx`
`  = (2π / t)^{d/2} |det Q|^{-1/2} exp (i π sgn Q / 4) ∫ exp (-2π² i ⟪Q⁻¹ ξ, ξ⟫ / t) 𝓕 a (ξ) dξ`,

with Mathlib's Fourier transform `𝓕 a (ξ) = ∫ exp (-2π i ⟪x, ξ⟫) a(x) dx`. The signature is
`sgn Q = d - 2 ind Q`, where the index `ind Q` is the negative index `sigNeg q` of any quadratic
form `q` with `q x = ⟪Q x, x⟫` (for instance a Hessian quadratic form, whose negative index is a
Morse index). Since `|exp (i u) - 1| ≤ |u|` and `∫ 𝓕 a = a 0`, the identity gives the leading
term as `t → ∞` with an explicit remainder (`TauCeti.norm_integral_cexp_inner_mul_sub_le`):

`|∫ exp (i t ⟪Q x, x⟫ / 2) a(x) dx - (2π / t)^{d/2} |det Q|^{-1/2} exp (i π sgn Q / 4) a(0)|`
`  ≤ (2π / t)^{d/2} |det Q|^{-1/2} (2π² ‖Q⁻¹‖ / t) ∫ ‖ξ‖² |𝓕 a (ξ)| dξ`.

This is the model case of the method of stationary phase at a nondegenerate critical point, to
which the Morse lemma reduces a general phase.

## Proof

In an orthonormal eigenbasis `v` of `Q`, with eigenvalues `μᵢ`, the phase is
`t ⟪Q x, x⟫ / 2 = ∑ (t μᵢ / 2) ⟪vᵢ, x⟫²`. Damping it by `exp (-π ε ‖x‖²)` gives the complex
Gaussian `exp (-∑ βᵢ ⟪vᵢ, x⟫²)` with `βᵢ = π ε - i t μᵢ / 2`, whose Fourier transform is a product
of one-dimensional Gaussians (`TauCeti.fourier_cexp_neg_sum_mul_inner_sq`). The pairing identity
`∫ g a = ∫ 𝓕⁻ g · 𝓕 a` (`MeasureTheory.Integrable.integral_mul_eq_integral_fourierInv_mul_fourier`)
moves the damped integral to the Fourier side, where every factor
`(π / βᵢ)^{1/2} exp (-π² ⟪vᵢ, ξ⟫² / βᵢ)` is bounded by `(2π / (t |μᵢ|))^{1/2}` uniformly in
`ε > 0`. Dominated convergence on both sides lets `ε → 0⁺`. At `ε = 0` the principal square root
of `π / βᵢ = 2π i / (t μᵢ)` is `(2π / (t |μᵢ|))^{1/2} exp (± i π / 4)`, with the sign of `μᵢ`;
the product of the eigenvalues is `det Q`, and the number of negative ones is `sigNeg q` by
Sylvester's law of inertia (`LinearMap.IsSymmetric.sigNeg_eq_ncard_eigenvalues_neg`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 1983,
  §7.6 and Lemma 7.7.3.
* C. Muscalu, W. Schlag, *Classical and Multilinear Harmonic Analysis*, Vol. I, Cambridge
  University Press, 2013, Lemma 12.12 (for `Q` a multiple of the identity).
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter VIII, §5.1.
-/

public section

open Complex Module MeasureTheory Filter Topology
open scoped Real FourierTransform RealInnerProductSpace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Parseval's pairing against a Schwartz function.** For an integrable `g` and a Schwartz
function `a`, `∫ g a = ∫ 𝓕⁻ g · 𝓕 a`. -/
theorem MeasureTheory.Integrable.integral_mul_eq_integral_fourierInv_mul_fourier {g : E → ℂ}
    (hg : Integrable g) (a : 𝓢(E, ℂ)) :
    ∫ x, g x * a x = ∫ ξ, 𝓕⁻ g ξ * 𝓕 (a : E → ℂ) ξ := by
  -- `𝓕` is `VectorFourier.fourierIntegral 𝐞 volume (innerₗ E)` by definition.
  have hF (f : E → ℂ) (ξ : E) : VectorFourier.fourierIntegral 𝐞 volume (innerₗ E) f ξ = 𝓕 f ξ := by
    rw [Real.fourier_eq]
    simp only [VectorFourier.fourierIntegral, innerₗ_apply_apply]
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext x y
    simp
  -- Self-adjointness of `𝓕`, paired with `𝓕⁻ a`, whose Fourier transform is `a`.
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
    Real.continuous_fourierChar continuous_inner hg ((𝓕⁻ a).integrable (μ := volume))
  simp only [hflip, hF, smul_eq_mul] at h
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq] at h
  rw [← h, ← integral_neg_eq_self]
  congr 1 with ξ
  rw [Real.fourierInv_eq_fourier_neg, SchwartzMap.fourierInv_apply_eq_fourier_neg,
    SchwartzMap.fourier_coe, neg_neg, mul_comm]

namespace TauCeti

section Fresnel

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The quadratic form `⟪Q x, x⟫` in an orthonormal eigenbasis `v` of `Q` with eigenvalues `μ`. -/
private theorem inner_apply_self_eq_sum {Q : E ≃L[ℝ] E} {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℝ E) {μ : Fin n → ℝ} (hv : ∀ i, Q (v i) = μ i • v i) (x : E) :
    ⟪Q x, x⟫ = ∑ i, μ i * ⟪v i, x⟫ ^ 2 := by
  have h := LinearMap.re_inner_apply_self_eq_sum_of_eigenbasis (Q : E →ₗ[ℝ] E) v
    (μ := μ) (by simpa using hv) x
  simpa [v.repr_apply_apply, sq_abs] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The dual quadratic form `⟪Q⁻¹ ξ, ξ⟫` in an orthonormal eigenbasis `v` of `Q`. -/
private theorem inner_symm_apply_self_eq_sum {Q : E ≃L[ℝ] E} {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℝ E) {μ : Fin n → ℝ} (hv : ∀ i, Q (v i) = μ i • v i) (ξ : E) :
    ⟪Q.symm ξ, ξ⟫ = ∑ i, (μ i)⁻¹ * ⟪v i, ξ⟫ ^ 2 := by
  have hμ (i : Fin n) : μ i ≠ 0 := by
    intro h
    have h0 : Q (v i) = Q 0 := by rw [hv, h, zero_smul, map_zero]
    simpa using congrArg norm (Q.injective h0) |>.symm.trans (v.orthonormal.1 i)
  have hsymm (i : Fin n) : Q.symm (v i) = (μ i)⁻¹ • v i := by
    apply Q.injective
    rw [Q.apply_symm_apply, map_smul, hv, smul_smul, inv_mul_cancel₀ (hμ i), one_smul]
  exact inner_apply_self_eq_sum (Q := Q.symm) v hsymm ξ

/-- Pairing the damped Gaussian `exp (-∑ βᵢ ⟪vᵢ, x⟫²)` with a Schwartz function, on the Fourier
side. -/
private theorem integral_cexp_neg_sum_mul_inner_sq_mul {ι : Type*} [Fintype ι]
    (v : OrthonormalBasis ι ℝ E) {β : ι → ℂ} (hβ : ∀ i, 0 < (β i).re) (a : 𝓢(E, ℂ)) :
    ∫ x, cexp (-∑ i, β i * (⟪v i, x⟫ : ℂ) ^ 2) * a x =
      ∫ ξ, (∏ i, (π / β i) ^ (1 / 2 : ℂ) * cexp (-π ^ 2 * (⟪v i, ξ⟫ : ℂ) ^ 2 / β i)) *
        𝓕 (a : E → ℂ) ξ := by
  rw [(integrable_cexp_neg_sum_mul_inner_sq v hβ).integral_mul_eq_integral_fourierInv_mul_fourier]
  congr 1 with ξ
  rw [Real.fourierInv_eq_fourier_neg, fourier_cexp_neg_sum_mul_inner_sq v hβ]
  simp [inner_neg_right]

/-- The Gaussian damping `exp (-π ε ∑ ⟪vᵢ, x⟫²)` disappears as `ε → 0⁺`. -/
private theorem tendsto_integral_cexp_damped_mul {n : ℕ} (v : OrthonormalBasis (Fin n) ℝ E)
    (c : Fin n → ℝ) (a : 𝓢(E, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x, cexp (-∑ i, (((π * ε : ℝ) : ℂ) - c i * I) * (⟪v i, x⟫ : ℂ) ^ 2) *
        a x) (𝓝[>] 0)
      (𝓝 (∫ x, cexp (((∑ i, c i * ⟪v i, x⟫ ^ 2 : ℝ) : ℂ) * I) * a x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖a x‖)
  · exact Eventually.of_forall fun ε ↦ (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine Eventually.of_forall fun x ↦ ?_
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [neg_re, re_sum]
    refine neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ ?_)
    norm_cast
    simp only [sub_re, ofReal_re, ofReal_im, mul_re, I_re, I_im, mul_zero, mul_one, sub_zero]
    positivity
  · exact a.integrable.norm
  · refine Eventually.of_forall fun x ↦ tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hcont : Continuous fun ε : ℝ ↦
        cexp (-∑ i, (((π * ε : ℝ) : ℂ) - c i * I) * (⟪v i, x⟫ : ℂ) ^ 2) * a x := by
      fun_prop
    convert hcont.tendsto 0 using 2
    simp only [mul_zero, ofReal_zero, zero_sub, neg_mul, Finset.sum_neg_distrib, neg_neg]
    push_cast
    rw [Finset.sum_mul]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- One factor of the transformed Gaussian is bounded by `(π / |im b|) ^ (1 / 2)` as long as
`re b ≥ 0`, uniformly in the damping. -/
private theorem norm_cpow_mul_cexp_le {b : ℂ} (hb : 0 ≤ b.re) (him : b.im ≠ 0) (y : ℝ) :
    ‖(π / b) ^ (1 / 2 : ℂ) * cexp (-π ^ 2 * (y : ℂ) ^ 2 / b)‖ ≤ (π / |b.im|) ^ (1 / 2 : ℝ) := by
  rw [norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, norm_cpow_real,
    norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  refine (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)).trans (mul_one _).le
  · gcongr
    exact abs_im_le_norm b
  · rw [Complex.norm_exp, Real.exp_le_one_iff, div_re]
    have h : (-(π : ℂ) ^ 2 * (y : ℂ) ^ 2) = ((-π ^ 2 * y ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (π * y)]) hb) (normSq_nonneg b)

/-- One factor of the transformed damped Gaussian is continuous in the damping parameter at
`ε = 0`, where it becomes the factor of the undamped Fresnel integral. -/
private theorem tendsto_cpow_mul_cexp_damped {c : ℝ} (hc : c ≠ 0) (y : ℝ) :
    Tendsto (fun ε : ℝ ↦ (π / (((π * ε : ℝ) : ℂ) - c * I)) ^ (1 / 2 : ℂ) *
        cexp (-π ^ 2 * (y : ℂ) ^ 2 / (((π * ε : ℝ) : ℂ) - c * I))) (𝓝 0)
      (𝓝 ((π / -(c * I)) ^ (1 / 2 : ℂ) * cexp (-π ^ 2 * (y : ℂ) ^ 2 / -(c * I)))) := by
  have hcont : Continuous fun ε : ℝ ↦ ((π * ε : ℝ) : ℂ) - c * I := by fun_prop
  have h0 : ((π * 0 : ℝ) : ℂ) - c * I = -(c * I) := by simp
  have hne : ((π * 0 : ℝ) : ℂ) - c * I ≠ 0 := by
    rw [h0, neg_ne_zero]
    exact mul_ne_zero (ofReal_ne_zero.mpr hc) I_ne_zero
  have hslit : (π : ℂ) / -(c * I) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    right
    rw [div_neg, neg_im, div_im]
    simpa [normSq_apply] using hc
  have h1 : ContinuousAt (fun ε : ℝ ↦ (π : ℂ) / (((π * ε : ℝ) : ℂ) - c * I)) 0 :=
    continuousAt_const.div hcont.continuousAt hne
  have h2 : ContinuousAt (fun ε : ℝ ↦ cexp (-π ^ 2 * (y : ℂ) ^ 2 / (((π * ε : ℝ) : ℂ) - c * I)))
      0 :=
    continuous_exp.continuousAt.comp (continuousAt_const.div hcont.continuousAt hne)
  have h := ((continuousAt_cpow_const (b := 1 / 2) hslit).comp_of_eq h1 (by rw [h0])).mul h2
  have h' := h.tendsto
  simp only [Pi.mul_def, Function.comp_def] at h'
  convert h' using 2
  rw [h0]

/-- The Fourier-side integrals converge as the damping `ε → 0⁺`, dominated by
`∏ᵢ (π / |cᵢ|) ^ (1 / 2) ‖𝓕 a‖`. -/
private theorem tendsto_integral_prod_cpow_mul_cexp_damped {n : ℕ}
    (v : OrthonormalBasis (Fin n) ℝ E) {c : Fin n → ℝ} (hc : ∀ i, c i ≠ 0) (a : 𝓢(E, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ ξ, (∏ i, (π / (((π * ε : ℝ) : ℂ) - c i * I)) ^ (1 / 2 : ℂ) *
        cexp (-π ^ 2 * (⟪v i, ξ⟫ : ℂ) ^ 2 / (((π * ε : ℝ) : ℂ) - c i * I))) *
          𝓕 (a : E → ℂ) ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ, (∏ i, (π / -(c i * I)) ^ (1 / 2 : ℂ) *
        cexp (-π ^ 2 * (⟪v i, ξ⟫ : ℂ) ^ 2 / -(c i * I))) * 𝓕 (a : E → ℂ) ξ)) := by
  have ha : 𝓕 (a : E → ℂ) = 𝓕 a := (SchwartzMap.fourier_coe a).symm
  rw [ha]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ ↦ (∏ i, (π / |c i|) ^ (1 / 2 : ℝ)) * ‖𝓕 a ξ‖)
  · exact Eventually.of_forall fun ε ↦ (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine Eventually.of_forall fun ξ ↦ ?_
    rw [norm_mul, Complex.norm_prod]
    refine mul_le_mul_of_nonneg_right
      (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ ?_) (norm_nonneg _)
    have h := norm_cpow_mul_cexp_le (b := ((π * ε : ℝ) : ℂ) - c i * I)
      (by simpa using (mul_pos Real.pi_pos hε).le) (by simpa using hc i) ⟪v i, ξ⟫
    simpa using h
  · exact (𝓕 a).integrable.norm.const_mul _
  · exact Eventually.of_forall fun ξ ↦ tendsto_nhdsWithin_of_tendsto_nhds
      ((tendsto_finsetProd _ fun i _ ↦ tendsto_cpow_mul_cexp_damped (hc i) _).mul_const _)

/-- The principal square root of `π / (-c i)` for real `c ≠ 0`: it is `(π / |c|) ^ (1 / 2)` times
the eighth root of unity `exp (± π i / 4)`, with the sign of `c`. -/
private theorem cpow_div_neg_mul_I {c : ℝ} (hc : c ≠ 0) :
    ((π : ℂ) / -(c * I)) ^ (1 / 2 : ℂ) =
      (((π / |c|) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        cexp (((π / 4 * if c < 0 then -1 else 1 : ℝ) : ℂ) * I) := by
  have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have hc' : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc
  rcases hc.lt_or_gt with hneg | hpos
  · have h : (π : ℂ) / -(c * I) = ((π / |c| : ℝ) : ℂ) * -I := by
      rw [abs_of_neg hneg]
      push_cast
      field_simp
      ring_nf
      rw [I_sq]
    simp only [hneg, ↓reduceIte]
    rw [h, ofReal_mul_cpow (by positivity),
      cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I, hhalf,
      ← ofReal_cpow (by positivity)]
    congr 2
    push_cast
    ring
  · have h : (π : ℂ) / -(c * I) = ((π / |c| : ℝ) : ℂ) * I := by
      rw [abs_of_pos hpos]
      push_cast
      field_simp
      ring_nf
      rw [I_sq]
    simp only [hpos.not_gt, ↓reduceIte]
    rw [h, ofReal_mul_cpow (by positivity), cpow_def_of_ne_zero I_ne_zero,
      log_I, hhalf, ← ofReal_cpow (by positivity)]
    congr 2
    push_cast
    ring

/-- One factor of the undamped Fourier-side product, for the eigenvalue `μ` and the coordinate
`y`, written as a positive real times two unimodular factors. -/
private theorem cpow_mul_cexp_eq {t μ : ℝ} (ht : 0 < t) (hμ : μ ≠ 0) (y : ℝ) :
    (π / -(((t * μ / 2 : ℝ) : ℂ) * I)) ^ (1 / 2 : ℂ) *
        cexp (-π ^ 2 * (y : ℂ) ^ 2 / -(((t * μ / 2 : ℝ) : ℂ) * I)) =
      (((2 * π / t) ^ (1 / 2 : ℝ) * |μ| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (((π / 4 * if μ < 0 then -1 else 1 : ℝ) : ℂ) * I) *
        cexp (((-(2 * π ^ 2 * (μ⁻¹ * y ^ 2) / t)) : ℝ) * I) := by
  have hc : t * μ / 2 ≠ 0 := div_ne_zero (mul_ne_zero ht.ne' hμ) two_ne_zero
  have hsign : (t * μ / 2 < 0) ↔ μ < 0 := by
    constructor <;> intro h <;> nlinarith
  have hreal : π / |t * μ / 2| = 2 * π / t * |μ|⁻¹ := by
    rw [abs_div, abs_mul, abs_of_pos ht, abs_two]
    field_simp
  rw [cpow_div_neg_mul_I hc, hreal, Real.mul_rpow (by positivity) (by positivity),
    Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
  simp only [hsign]
  congr 2
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- The undamped Fourier-side product over all eigenvalues. -/
private theorem prod_cpow_mul_cexp_eq {n : ℕ} {t : ℝ} (ht : 0 < t) {μ : Fin n → ℝ}
    (hμ : ∀ i, μ i ≠ 0) (y : Fin n → ℝ) :
    ∏ i, (π / -(((t * μ i / 2 : ℝ) : ℂ) * I)) ^ (1 / 2 : ℂ) *
        cexp (-π ^ 2 * (y i : ℂ) ^ 2 / -(((t * μ i / 2 : ℝ) : ℂ) * I)) =
      (((2 * π / t) ^ ((n : ℝ) / 2) * |∏ i, μ i| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (((π / 4 * ((n : ℝ) - 2 * {i | μ i < 0}.ncard) : ℝ) : ℂ) * I) *
        cexp (((-(2 * π ^ 2 * (∑ i, (μ i)⁻¹ * y i ^ 2) / t)) : ℝ) * I) := by
  simp_rw [cpow_mul_cexp_eq ht (hμ _), Finset.prod_mul_distrib, ← Complex.exp_sum,
    ← ofReal_prod]
  congr 3
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.finsetProd_rpow _ _ fun i _ ↦ abs_nonneg _, Finset.abs_prod]
    ring_nf
  · rw [← Finset.sum_mul, ← ofReal_sum, ← Finset.mul_sum]
    congr 3
    have hk : ({i | μ i < 0} : Set (Fin n)).ncard = (Finset.univ.filter fun i ↦ μ i < 0).card := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
    have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin n ↦ μ i < 0)
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hk]
    simp only [nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hcard ⊢
    rw [← (by exact_mod_cast hcard : ((_ + _ : ℕ) : ℝ) = n)]
    push_cast
    ring
  · rw [← Finset.sum_mul, ← ofReal_sum]
    congr 2
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]

/-- **Fresnel integrals with a quadratic phase.** Let `Q` be an invertible self-adjoint operator
on `E`, of dimension `d`, and `q` a quadratic form with `q x = ⟪Q x, x⟫`, so that
`sgn Q = d - 2 sigNeg q` is the signature of `Q`. For a Schwartz function `a` and `t > 0`,
`∫ exp (i t ⟪Q x, x⟫ / 2) a(x) dx` equals
`(2π / t)^{d/2} |det Q|^{-1/2} exp (i π sgn Q / 4) ∫ exp (-2π² i ⟪Q⁻¹ ξ, ξ⟫ / t) 𝓕 a (ξ) dξ`. -/
theorem integral_cexp_inner_mul_eq {Q : E ≃L[ℝ] E} (hQ : IsSelfAdjoint (Q : E →L[ℝ] E))
    {q : QuadraticForm ℝ E} (hq : ∀ x, q x = ⟪Q x, x⟫) (a : 𝓢(E, ℂ)) {t : ℝ} (ht : 0 < t) :
    ∫ x, cexp (((t * ⟪Q x, x⟫ / 2 : ℝ) : ℂ) * I) * a x =
      (((2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (((π / 4 * ((finrank ℝ E : ℝ) - 2 * sigNeg q)) : ℝ) * I) *
        ∫ ξ, cexp (((-(2 * π ^ 2 * ⟪Q.symm ξ, ξ⟫ / t)) : ℝ) * I) * 𝓕 (a : E → ℂ) ξ := by
  have hS := hQ.isSymmetric
  set v := hS.eigenvectorBasis rfl
  set μ := hS.eigenvalues rfl
  have hv (i : Fin (finrank ℝ E)) : Q (v i) = μ i • v i :=
    hS.apply_eigenvectorBasis rfl i
  have hμ : ∀ i, μ i ≠ 0 :=
    hS.eigenvalues_ne_zero_of_ker_eq_bot rfl (by simp)
  set c : Fin (finrank ℝ E) → ℝ := fun i ↦ t * μ i / 2
  have hc (i : Fin (finrank ℝ E)) : c i ≠ 0 :=
    div_ne_zero (mul_ne_zero ht.ne' (hμ i)) two_ne_zero
  -- For `ε > 0` the damped integrals agree with their Fourier-side form; let `ε → 0⁺`.
  have hlim := tendsto_nhds_unique (tendsto_integral_cexp_damped_mul v c a)
    ((tendsto_integral_prod_cpow_mul_cexp_damped v hc a).congr'
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦
        (integral_cexp_neg_sum_mul_inner_sq_mul v
          (fun i ↦ by simpa using mul_pos Real.pi_pos hε) a).symm))
  have hdet : LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E) = ∏ i, μ i :=
    hS.det_eq_prod_eigenvalues rfl
  have hneg : sigNeg q = {i | μ i < 0}.ncard :=
    hS.sigNeg_eq_ncard_eigenvalues_neg rfl (by simpa using hq)
  calc ∫ x, cexp (((t * ⟪Q x, x⟫ / 2 : ℝ) : ℂ) * I) * a x
      = ∫ x, cexp (((∑ i, c i * ⟪v i, x⟫ ^ 2 : ℝ) : ℂ) * I) * a x := by
        congr 1 with x
        rw [inner_apply_self_eq_sum v hv, Finset.mul_sum, Finset.sum_div]
        congr 4
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [c]; ring
    _ = _ := hlim
    _ = ∫ ξ, (((2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (((π / 4 * ((finrank ℝ E : ℝ) - 2 * sigNeg q)) : ℝ) * I) *
        (cexp (((-(2 * π ^ 2 * ⟪Q.symm ξ, ξ⟫ / t)) : ℝ) * I) * 𝓕 (a : E → ℂ) ξ) := by
        congr 1 with ξ
        rw [prod_cpow_mul_cexp_eq ht hμ, hdet, hneg, inner_symm_apply_self_eq_sum v hv]
        ring
    _ = _ := integral_const_mul _ _

/-- **The leading term of a Fresnel integral.** With `Q`, `q` and `t > 0` as in
`TauCeti.integral_cexp_inner_mul_eq`, the integral `∫ exp (i t ⟪Q x, x⟫ / 2) a(x) dx` differs from
`(2π / t)^{d/2} |det Q|^{-1/2} exp (i π sgn Q / 4) a(0)` by at most
`(2π / t)^{d/2} |det Q|^{-1/2} (2π² ‖Q⁻¹‖ / t) ∫ ‖ξ‖² |𝓕 a (ξ)| dξ`, which is `O(t^{-d/2-1})`. -/
theorem norm_integral_cexp_inner_mul_sub_le {Q : E ≃L[ℝ] E}
    (hQ : IsSelfAdjoint (Q : E →L[ℝ] E)) {q : QuadraticForm ℝ E} (hq : ∀ x, q x = ⟪Q x, x⟫)
    (a : 𝓢(E, ℂ)) {t : ℝ} (ht : 0 < t) :
    ‖(∫ x, cexp (((t * ⟪Q x, x⟫ / 2 : ℝ) : ℂ) * I) * a x) -
        (((2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          cexp (((π / 4 * ((finrank ℝ E : ℝ) - 2 * sigNeg q)) : ℝ) * I) * a 0‖ ≤
      (2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) *
        (2 * π ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ / t) * ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (a : E → ℂ) ξ‖ := by
  have hC : 0 ≤ (2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
      |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) := by positivity
  have ha : 𝓕 (a : E → ℂ) = 𝓕 a := (SchwartzMap.fourier_coe a).symm
  have hint : Integrable fun ξ ↦
      cexp (((-(2 * π ^ 2 * ⟪Q.symm ξ, ξ⟫ / t)) : ℝ) * I) * 𝓕 (a : E → ℂ) ξ := by
    rw [ha]
    refine (𝓕 a).integrable.mono (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    exact Eventually.of_forall fun ξ ↦ by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  -- The remainder is the pairing of `exp (-2π² i ⟪Q⁻¹ ξ, ξ⟫ / t) - 1` with `𝓕 a`.
  have hbound : ‖∫ ξ, (cexp (((-(2 * π ^ 2 * ⟪Q.symm ξ, ξ⟫ / t)) : ℝ) * I) * 𝓕 (a : E → ℂ) ξ -
      𝓕 (a : E → ℂ) ξ)‖ ≤
        2 * π ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ / t * ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (a : E → ℂ) ξ‖ := by
    rw [← integral_const_mul, ha]
    refine norm_integral_le_of_norm_le ((SchwartzMap.integrable_pow_mul volume (𝓕 a) 2).const_mul _)
      (Eventually.of_forall fun ξ ↦ ?_)
    have hinner : |⟪Q.symm ξ, ξ⟫| ≤ ‖(Q.symm : E →L[ℝ] E)‖ * ‖ξ‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((Q.symm : E →L[ℝ] E).le_opNorm ξ) (norm_nonneg _)
    have hu : ‖cexp (((-(2 * π ^ 2 * ⟪Q.symm ξ, ξ⟫ / t)) : ℝ) * I) - 1‖ ≤
        2 * π ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ / t * ‖ξ‖ ^ 2 := by
      rw [mul_comm _ I]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_pos ht,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π ^ 2)]
      calc 2 * π ^ 2 * |⟪Q.symm ξ, ξ⟫| / t
          ≤ 2 * π ^ 2 * (‖(Q.symm : E →L[ℝ] E)‖ * ‖ξ‖ ^ 2) / t := by gcongr
        _ = 2 * π ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ / t * ‖ξ‖ ^ 2 := by ring
    rw [← sub_one_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  rw [integral_cexp_inner_mul_eq hQ hq a ht, ← SchwartzMap.integral_fourier_eq a, ← ha, ← mul_sub,
    ← integral_sub hint (by rw [ha]; exact (𝓕 a).integrable), norm_mul, norm_mul, norm_real,
    Real.norm_of_nonneg hC, norm_exp_ofReal_mul_I, mul_one]
  exact (mul_le_mul_of_nonneg_left hbound hC).trans_eq (mul_assoc _ _ _).symm

end Fresnel

end TauCeti
