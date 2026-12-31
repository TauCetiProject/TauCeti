/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Analysis.Distribution.SchwartzSpace.QuadDiffOp
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Complex.Sqrt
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
(`IsSelfAdjoint.integral_cexp_inner_mul_eq`):

`∫ exp (i t ⟪Q x, x⟫ / 2) a(x) dx`
`  = (2π / t)^{d/2} |det Q|^{-1/2} exp (i π sgn Q / 4) ∫ exp (-2π² i ⟪Q⁻¹ ξ, ξ⟫ / t) 𝓕 a (ξ) dξ`,

with Mathlib's Fourier transform `𝓕 a (ξ) = ∫ exp (-2π i ⟪x, ξ⟫) a(x) dx`. The signature is
`sgn Q = d - 2 ind Q`, where the index `ind Q` is the negative index `sigNeg q` of any quadratic
form `q` with `q x = ⟪Q x, x⟫` (for instance a Hessian quadratic form, whose negative index is a
Morse index). Expanding the exponential on the Fourier side gives the asymptotic expansion as
`t → ∞` to every order `n` with an explicit remainder
(`IsSelfAdjoint.norm_integral_cexp_inner_mul_sub_sum_le`): with `D = ∑ᵢ ∂_{Q⁻¹ bᵢ} ∂_{bᵢ}` for an
orthonormal basis `b` (`SchwartzMap.quadDiffOpCLM`),

`∫ exp (i t ⟪Q x, x⟫ / 2) a(x) dx`
`  = (2π / t)^{d/2} |det Q|^{-1/2} exp (i π sgn Q / 4) (∑_{ν<n} (i/(2t))^ν/ν! · D^ν a(0) + R)`,

with `|R| ≤ (2t)^{-n}/n! ∫ |𝓕 (D^n a)|`. For `n = 1` this is the leading term
(`IsSelfAdjoint.norm_integral_cexp_inner_mul_sub_le`):

`|∫ exp (i t ⟪Q x, x⟫ / 2) a(x) dx - (2π / t)^{d/2} |det Q|^{-1/2} exp (i π sgn Q / 4) a(0)|`
`  ≤ (2π / t)^{d/2} |det Q|^{-1/2} (2π² ‖Q⁻¹‖ / t) ∫ ‖ξ‖² |𝓕 a (ξ)| dξ`.

This is the model case of the method of stationary phase at a nondegenerate critical point, to
which the Morse lemma reduces a general phase.

## Proof

In an orthonormal eigenbasis `v` of `Q`, with eigenvalues `μᵢ`, the phase is
`t ⟪Q x, x⟫ / 2 = ∑ (t μᵢ / 2) ⟪vᵢ, x⟫²`. Damping it by `exp (-π ε ‖x‖²)` gives the complex
Gaussian `exp (-∑ βᵢ ⟪vᵢ, x⟫²)` with `βᵢ = π ε - i t μᵢ / 2`, whose Fourier transform is a product
of one-dimensional Gaussians (`OrthonormalBasis.fourier_cexp_neg_sum_mul_inner_sq`). The pairing
identity `∫ g a = ∫ 𝓕⁻ g · 𝓕 a`
(`MeasureTheory.Integrable.integral_mul_eq_integral_fourierInv_mul_fourier`) moves the damped
integral to the Fourier side (`OrthonormalBasis.integral_cexp_neg_sum_mul_inner_sq_mul`),
where every factor `(π / βᵢ)^{1/2} exp (-π² ⟪vᵢ, ξ⟫² / βᵢ)` is bounded by `(2π / (t |μᵢ|))^{1/2}`
uniformly in `ε > 0` (`TauCeti.norm_pi_div_cpow_mul_cexp_le`). Dominated convergence on both sides
lets `ε → 0⁺`. At `ε = 0` the principal square root of `π / βᵢ = 2π i / (t μᵢ)` is
`(2π / (t |μᵢ|))^{1/2} exp (± i π / 4)`, with the sign of `μᵢ`
(`Complex.ofReal_mul_I_cpow_one_half`);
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

open Complex Module MeasureTheory Filter SchwartzMap Topology
open scoped Nat Real FourierTransform RealInnerProductSpace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti

section Fresnel

/-- The Gaussian damping `exp (-π ε ∑ ⟪vᵢ, x⟫²)` disappears as `ε → 0⁺`: since
`∑ ⟪vᵢ, x⟫² = ‖x‖²`, this is Mathlib's `Real.tendsto_integral_cexp_sq_smul` at `(π ε)⁻¹`. -/
private theorem tendsto_integral_cexp_damped_mul {n : ℕ} (v : OrthonormalBasis (Fin n) ℝ E)
    (c : Fin n → ℝ) (a : 𝓢(E, ℂ)) :
    Tendsto (fun ε : ℝ ↦ ∫ x, cexp (-∑ i, (((π * ε : ℝ) : ℂ) - c i * I) * (⟪v i, x⟫ : ℂ) ^ 2) *
        a x) (𝓝[>] 0)
      (𝓝 (∫ x, cexp (((∑ i, c i * ⟪v i, x⟫ ^ 2 : ℝ) : ℂ) * I) * a x)) := by
  have hf : Integrable fun x ↦ cexp (((∑ i, c i * ⟪v i, x⟫ ^ 2 : ℝ) : ℂ) * I) * a x :=
    a.integrable.mono (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x ↦ by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul])
  have hε : Tendsto (fun ε : ℝ ↦ (π * ε)⁻¹) (𝓝[>] 0) atTop := by
    simpa only [mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr Real.pi_pos)
  refine ((Real.tendsto_integral_cexp_sq_smul hf).comp hε).congr fun ε ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  -- The damping `exp (-π ε ‖x‖²)` and the phase combine into one exponential.
  have hexp : -((π * ε : ℝ) : ℂ) * ((‖x‖ : ℝ) : ℂ) ^ 2 +
      ((∑ i, c i * ⟪v i, x⟫ ^ 2 : ℝ) : ℂ) * I =
        -∑ i, (((π * ε : ℝ) : ℂ) - c i * I) * (⟪v i, x⟫ : ℂ) ^ 2 := by
    rw [← ofReal_pow, ← v.sum_sq_inner_right x]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  beta_reduce
  rw [inv_inv, smul_eq_mul, ← mul_assoc, ← Complex.exp_add, hexp]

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
    have h := norm_pi_div_cpow_mul_cexp_le (b := ((π * ε : ℝ) : ℂ) - c i * I)
      (by simpa using (mul_pos Real.pi_pos hε).le) (by simpa using hc i) ⟪v i, ξ⟫
    simpa using h
  · exact (𝓕 a).integrable.norm.const_mul _
  · exact Eventually.of_forall fun ξ ↦ tendsto_nhdsWithin_of_tendsto_nhds
      ((tendsto_finsetProd _ fun i _ ↦ tendsto_cpow_mul_cexp_damped (hc i) _).mul_const _)

/-- One factor of the undamped Fourier-side product, for the eigenvalue `μ` and the coordinate
`y`, written as a positive real times two unimodular factors. -/
private theorem cpow_mul_cexp_eq {t μ : ℝ} (ht : 0 < t) (hμ : μ ≠ 0) (y : ℝ) :
    (π / -(((t * μ / 2 : ℝ) : ℂ) * I)) ^ (1 / 2 : ℂ) *
        cexp (-π ^ 2 * (y : ℂ) ^ 2 / -(((t * μ / 2 : ℝ) : ℂ) * I)) =
      (((2 * π / t) ^ (1 / 2 : ℝ) * |μ| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (((π / 4 * if μ < 0 then -1 else 1 : ℝ) : ℂ) * I) *
        cexp (((-(2 * π ^ 2 * (μ⁻¹ * y ^ 2) / t)) : ℝ) * I) := by
  -- `π / -(c i) = (π / c) i` for real `c`; its half-power is `Complex.ofReal_mul_I_cpow_one_half`.
  have hdiv : (π : ℂ) / -(((t * μ / 2 : ℝ) : ℂ) * I) = ((2 * π / (t * μ) : ℝ) : ℂ) * I := by
    have hμ' : (μ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
    push_cast
    field_simp
    linear_combination -I_sq
  have hsign : Real.sign (2 * π / (t * μ)) = if μ < 0 then -1 else 1 := by
    rcases hμ.lt_or_gt with hneg | hpos
    · simp only [hneg, ↓reduceIte]
      exact Real.sign_of_neg
        (div_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg ht hneg))
    · simp only [hpos.not_gt, ↓reduceIte]
      exact Real.sign_of_pos (by positivity)
  have hsqrt : √|2 * π / (t * μ)| = (2 * π / t) ^ (1 / 2 : ℝ) * |μ| ^ (-(1 / 2 : ℝ)) := by
    have habs : |2 * π / (t * μ)| = 2 * π / t * |μ|⁻¹ := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), abs_mul, abs_of_pos ht]
      field_simp
    rw [Real.sqrt_eq_rpow, habs, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
  rw [hdiv, ofReal_mul_I_cpow_one_half, hsign, hsqrt]
  congr 2
  · congr 1
    push_cast
    ring
  · push_cast
    field_simp
    linear_combination (y : ℂ) ^ 2 * I_sq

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
  · -- The constant factors multiply to `(2π / t)^{n/2}`, the eigenvalue factors to
    -- `|∏ᵢ μᵢ|^{-1/2}`.
    have hconst : ∏ _i : Fin n, (2 * π / t) ^ (1 / 2 : ℝ) = (2 * π / t) ^ ((n : ℝ) / 2) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      congr 1
      ring
    have habs : ∏ i, |μ i| ^ (-(1 / 2 : ℝ)) = |∏ i, μ i| ^ (-(1 / 2 : ℝ)) := by
      rw [Real.finsetProd_rpow _ _ fun i _ ↦ abs_nonneg _, Finset.abs_prod]
    rw [Finset.prod_mul_distrib, hconst, habs]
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
theorem _root_.IsSelfAdjoint.integral_cexp_inner_mul_eq {Q : E ≃L[ℝ] E}
    (hQ : IsSelfAdjoint (Q : E →L[ℝ] E))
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
        (v.integral_cexp_neg_sum_mul_inner_sq_mul
          (fun i ↦ by simpa using mul_pos Real.pi_pos hε) a).symm))
  have hdet : LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E) = ∏ i, μ i :=
    hS.det_eq_prod_eigenvalues rfl
  have hneg : sigNeg q = {i | μ i < 0}.ncard :=
    hS.sigNeg_eq_ncard_eigenvalues_neg rfl (by simpa using hq)
  have hQ_inner (x : E) : ⟪Q x, x⟫ = ∑ i, μ i * ⟪v i, x⟫ ^ 2 :=
    ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E).inner_apply_self_eq_sum_of_eigenbasis v hv x
  have hQ_symm_inner (ξ : E) : ⟪Q.symm ξ, ξ⟫ = ∑ i, (μ i)⁻¹ * ⟪v i, ξ⟫ ^ 2 :=
    Q.toLinearEquiv.inner_symm_apply_self_eq_sum_of_eigenbasis v hv ξ
  calc ∫ x, cexp (((t * ⟪Q x, x⟫ / 2 : ℝ) : ℂ) * I) * a x
      = ∫ x, cexp (((∑ i, c i * ⟪v i, x⟫ ^ 2 : ℝ) : ℂ) * I) * a x := by
        congr 1 with x
        rw [hQ_inner, Finset.mul_sum, Finset.sum_div]
        congr 4
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [c]; ring
    _ = _ := hlim
    _ = ∫ ξ, (((2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        cexp (((π / 4 * ((finrank ℝ E : ℝ) - 2 * sigNeg q)) : ℝ) * I) *
        (cexp (((-(2 * π ^ 2 * ⟪Q.symm ξ, ξ⟫ / t)) : ℝ) * I) * 𝓕 (a : E → ℂ) ξ) := by
        congr 1 with ξ
        rw [prod_cpow_mul_cexp_eq ht hμ, hdet, hneg, hQ_symm_inner]
        ring
    _ = _ := integral_const_mul _ _

/-- **The asymptotic expansion of a Fresnel integral.** With `Q`, `q` and `t > 0` as in
`IsSelfAdjoint.integral_cexp_inner_mul_eq`, and `D = ∑ᵢ ∂_{Q⁻¹ bᵢ} ∂_{bᵢ}` for an orthonormal basis
`b` (`SchwartzMap.quadDiffOpCLM`), the integral `∫ exp (i t ⟪Q x, x⟫ / 2) a(x) dx` differs from
`(2π / t)^{d/2} |det Q|^{-1/2} exp (i π sgn Q / 4) ∑_{ν<n} (i/(2t))^ν/ν! · D^ν a(0)` by at most
`(2π / t)^{d/2} |det Q|^{-1/2} (2t)^{-n}/n! ∫ |𝓕 (D^n a)|`, which is `O(t^{-d/2-n})`. -/
theorem _root_.IsSelfAdjoint.norm_integral_cexp_inner_mul_sub_sum_le {Q : E ≃L[ℝ] E}
    (hQ : IsSelfAdjoint (Q : E →L[ℝ] E)) {q : QuadraticForm ℝ E} (hq : ∀ x, q x = ⟪Q x, x⟫)
    (a : 𝓢(E, ℂ)) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖(∫ x, cexp (((t * ⟪Q x, x⟫ / 2 : ℝ) : ℂ) * I) * a x) -
        (((2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          cexp (((π / 4 * ((finrank ℝ E : ℝ) - 2 * sigNeg q)) : ℝ) * I) *
          ∑ ν ∈ Finset.range n, (I / (2 * t)) ^ ν / (ν ! : ℂ) *
            (quadDiffOpCLM ℂ ℂ (Q.symm : E →L[ℝ] E) ^ ν) a 0‖ ≤
      (2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) *
        ((2 * t)⁻¹ ^ n / (n ! : ℝ) *
          ∫ ξ, ‖𝓕 ((quadDiffOpCLM ℂ ℂ (Q.symm : E →L[ℝ] E) ^ n) a) ξ‖) := by
  have hexp := norm_integral_cexp_inner_mul_fourier_sub_sum_le (Q.symm : E →L[ℝ] E) a n ht
  simp only [ContinuousLinearEquiv.coe_coe, real_inner_comm (Q.symm _)] at hexp
  rw [hQ.integral_cexp_inner_mul_eq hq a ht, ← mul_sub, norm_mul, norm_mul, norm_real,
    norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by positivity), ← SchwartzMap.fourier_coe]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **The leading term of a Fresnel integral.** With `Q`, `q` and `t > 0` as in
`IsSelfAdjoint.integral_cexp_inner_mul_eq`, the integral `∫ exp (i t ⟪Q x, x⟫ / 2) a(x) dx`
differs from `(2π / t)^{d/2} |det Q|^{-1/2} exp (i π sgn Q / 4) a(0)` by at most
`(2π / t)^{d/2} |det Q|^{-1/2} (2π² ‖Q⁻¹‖ / t) ∫ ‖ξ‖² |𝓕 a (ξ)| dξ`, which is `O(t^{-d/2-1})`. -/
theorem _root_.IsSelfAdjoint.norm_integral_cexp_inner_mul_sub_le {Q : E ≃L[ℝ] E}
    (hQ : IsSelfAdjoint (Q : E →L[ℝ] E)) {q : QuadraticForm ℝ E} (hq : ∀ x, q x = ⟪Q x, x⟫)
    (a : 𝓢(E, ℂ)) {t : ℝ} (ht : 0 < t) :
    ‖(∫ x, cexp (((t * ⟪Q x, x⟫ / 2 : ℝ) : ℂ) * I) * a x) -
        (((2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          cexp (((π / 4 * ((finrank ℝ E : ℝ) - 2 * sigNeg q)) : ℝ) * I) * a 0‖ ≤
      (2 * π / t) ^ ((finrank ℝ E : ℝ) / 2) *
          |LinearMap.det ((Q : E →L[ℝ] E) : E →ₗ[ℝ] E)| ^ (-(1 / 2 : ℝ)) *
        (2 * π ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ / t) * ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 (a : E → ℂ) ξ‖ := by
  have hmain := hQ.norm_integral_cexp_inner_mul_sub_sum_le hq a 1 ht
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
    one_apply_eq_self, pow_one, Nat.factorial_one] at hmain
  refine hmain.trans ?_
  rw [mul_assoc _ (2 * π ^ 2 * _ / t)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← SchwartzMap.fourier_coe, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono
    ((𝓕 (quadDiffOpCLM ℂ ℂ (Q.symm : E →L[ℝ] E) a)).integrable.norm.const_mul _)
    ((SchwartzMap.integrable_pow_mul volume (𝓕 a) 2).const_mul _) fun ξ ↦ ?_
  have hinner : |⟪ξ, Q.symm ξ⟫| ≤ ‖(Q.symm : E →L[ℝ] E)‖ * ‖ξ‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [sq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((Q.symm : E →L[ℝ] E).le_opNorm ξ) (norm_nonneg _)
  simp only [fourier_quadDiffOpCLM_apply, norm_smul, norm_mul, norm_neg, norm_pow, Real.norm_eq_abs,
    ContinuousLinearEquiv.coe_coe, abs_of_pos Real.pi_pos, Nat.abs_ofNat]
  calc (2 * t)⁻¹ * ((2 * π) ^ 2 * |⟪ξ, Q.symm ξ⟫| * ‖𝓕 a ξ‖)
      ≤ (2 * t)⁻¹ * ((2 * π) ^ 2 * (‖(Q.symm : E →L[ℝ] E)‖ * ‖ξ‖ ^ 2) * ‖𝓕 a ξ‖) := by gcongr
    _ = 2 * π ^ 2 * ‖(Q.symm : E →L[ℝ] E)‖ / t * (‖ξ‖ ^ 2 * ‖𝓕 a ξ‖) := by
        field_simp

end Fresnel

end TauCeti
