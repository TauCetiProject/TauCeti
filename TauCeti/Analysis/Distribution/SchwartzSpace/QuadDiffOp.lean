/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.SpecialFunctions.Exp.Taylor

/-!
# Constant-coefficient second-order operators on Schwartz functions

For a linear endomorphism `T` of a finite-dimensional real inner product space `E`, the operator
`SchwartzMap.quadDiffOpCLM 𝕜 F T` sends a Schwartz function `u : 𝓢(E, F)` to

`D_T u = ∑ᵢ ∂_{T bᵢ} ∂_{bᵢ} u`,

for any orthonormal basis `b` of `E`. It is the trace of the second derivative of `u` against `T`;
the identity gives the Laplacian. On the Fourier side `D_T` is multiplication by the quadratic form
`-(2π)² ⟪ξ, T ξ⟫`.

Consequently `exp (-2π² i ⟪ξ, T ξ⟫ / t)` is the symbol of `exp (i D_T / (2t))`, and pairing it with
`𝓕 u` gives the asymptotic expansion `∑_ν (i/(2t))^ν/ν! · D_T^ν u(0)` as `t → ∞`. The remainder
after the terms with `ν < n` is at most `(2t)^{-n}/n! · ∫ |𝓕 (D_T^n u)|`. This is the source of the
higher-order terms in the method of stationary phase.

## Main declarations

* `SchwartzMap.quadDiffOpCLM`: the operator `D_T`, as a continuous linear map.
* `SchwartzMap.quadDiffOpCLM_apply_eq_tensorLineDerivTwo`: its formula without a basis, as the
  contraction of the second derivative with a tensor.
* `SchwartzMap.quadDiffOpCLM_apply_eq_sum`: its formula in any orthonormal basis.
* `SchwartzMap.quadDiffOpCLM_zero`, `SchwartzMap.quadDiffOpCLM_add`,
  `SchwartzMap.quadDiffOpCLM_smul_apply`: it is linear in `T`.
* `SchwartzMap.quadDiffOpCLM_id`: the operator of the identity is the Laplacian.
* `SchwartzMap.fourier_quadDiffOpCLM_apply`, `SchwartzMap.fourier_quadDiffOpCLM_pow_apply`: the
  Fourier transform of `D_T u` and of `D_T^n u`.
* `SchwartzMap.norm_integral_cexp_inner_mul_fourier_sub_sum_le`: the expansion of
  `∫ exp (-2π² i ⟪ξ, T ξ⟫ / t) 𝓕 u(ξ) dξ`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, 2nd ed., Springer,
  1990, Lemma 7.7.3.
-/

public section

open Complex Filter Finset LineDeriv MeasureTheory
open scoped FourierTransform Laplacian LineDeriv Nat Real RealInnerProductSpace SchwartzMap
  TensorProduct

namespace SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Definition

variable (𝕜 : Type*) [RCLike 𝕜] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedSpace 𝕜 F]

variable (F) in
/-- The second-order operator `u ↦ ∑ᵢ ∂_{T bᵢ} ∂_{bᵢ} u` on Schwartz functions, for a linear
endomorphism `T` of `E`. The sum does not depend on the orthonormal basis `b`
(`SchwartzMap.quadDiffOpCLM_apply_eq_sum`). -/
noncomputable def quadDiffOpCLM (T : E →L[ℝ] E) : 𝓢(E, F) →L[𝕜] 𝓢(E, F) :=
  ∑ i, lineDerivOpCLM 𝕜 𝓢(E, F) (T (stdOrthonormalBasis ℝ E i)) ∘L
    lineDerivOpCLM 𝕜 𝓢(E, F) (stdOrthonormalBasis ℝ E i)

/-- The operator `quadDiffOpCLM 𝕜 F T` without a basis: it contracts the second derivative with the
image of the canonical tensor of `E` under `T ⊗ id`. -/
theorem quadDiffOpCLM_apply_eq_tensorLineDerivTwo (T : E →L[ℝ] E) (u : 𝓢(E, F)) :
    quadDiffOpCLM 𝕜 F T u = tensorLineDerivTwo ℝ u
      (TensorProduct.map (T : E →ₗ[ℝ] E) LinearMap.id
        (InnerProductSpace.canonicalCovariantTensor E)) := by
  rw [tensorLineDerivTwo_map_canonicalCovariantTensor_eq_sum (stdOrthonormalBasis ℝ E)]
  simp [quadDiffOpCLM]

/-- The operator `quadDiffOpCLM 𝕜 F T` in any orthonormal basis. -/
theorem quadDiffOpCLM_apply_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (T : E →L[ℝ] E) (u : 𝓢(E, F)) : quadDiffOpCLM 𝕜 F T u = ∑ i, ∂_{T (b i)} (∂_{b i} u) := by
  rw [quadDiffOpCLM_apply_eq_tensorLineDerivTwo,
    tensorLineDerivTwo_map_canonicalCovariantTensor_eq_sum b]
  simp only [ContinuousLinearMap.coe_coe]

/-- The operator of the zero endomorphism is zero. -/
@[simp]
theorem quadDiffOpCLM_zero : quadDiffOpCLM 𝕜 F (0 : E →L[ℝ] E) = 0 :=
  ContinuousLinearMap.ext fun u ↦ by
    simp [quadDiffOpCLM_apply_eq_tensorLineDerivTwo]

/-- The operator `quadDiffOpCLM 𝕜 F T` is additive in `T`. -/
theorem quadDiffOpCLM_add (S T : E →L[ℝ] E) :
    quadDiffOpCLM 𝕜 F (S + T) = quadDiffOpCLM 𝕜 F S + quadDiffOpCLM 𝕜 F T :=
  ContinuousLinearMap.ext fun u ↦ by
    simp [quadDiffOpCLM_apply_eq_tensorLineDerivTwo, TensorProduct.map_add_left]

/-- The operator `quadDiffOpCLM 𝕜 F T` is homogeneous in `T`. -/
theorem quadDiffOpCLM_smul_apply (c : ℝ) (T : E →L[ℝ] E) (u : 𝓢(E, F)) :
    quadDiffOpCLM 𝕜 F (c • T) u = c • quadDiffOpCLM 𝕜 F T u := by
  simp [quadDiffOpCLM_apply_eq_tensorLineDerivTwo, TensorProduct.map_smul_left]

/-- The operator of the identity is the Laplacian. -/
@[simp]
theorem quadDiffOpCLM_id (u : 𝓢(E, F)) :
    quadDiffOpCLM 𝕜 F (ContinuousLinearMap.id ℝ E) u = Δ u := by
  simp [quadDiffOpCLM_apply_eq_sum 𝕜 (stdOrthonormalBasis ℝ E),
    laplacian_eq_sum (stdOrthonormalBasis ℝ E)]

end Definition

section Fourier

variable [MeasurableSpace E] [BorelSpace E]

section VectorValued

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On the Fourier side, `D_T` is multiplication by `-(2π)² ⟪ξ, T ξ⟫`. -/
theorem fourier_quadDiffOpCLM_apply (T : E →L[ℝ] E) (u : 𝓢(E, F)) (ξ : E) :
    𝓕 (quadDiffOpCLM ℂ F T u) ξ = (-(2 * π) ^ 2 * ⟪ξ, T ξ⟫) • 𝓕 u ξ := by
  let b := stdOrthonormalBasis ℝ E
  have hsum : ∑ i, ⟪ξ, T (b i)⟫ * ⟪ξ, b i⟫ = ⟪ξ, T ξ⟫ := by
    simp only [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm (b _) ξ]
    exact b.sum_inner_mul_inner _ _
  rw [quadDiffOpCLM_apply_eq_sum ℂ b, FourierTransform.fourier_sum, sum_apply]
  simp only [fourier_lineDerivOp_lineDerivOp_apply, ← Finset.sum_smul, ← Finset.mul_sum, hsum]

/-- On the Fourier side, `D_T^n` is multiplication by the `n`-th power of `-(2π)² ⟪ξ, T ξ⟫`. -/
theorem fourier_quadDiffOpCLM_pow_apply (T : E →L[ℝ] E) (n : ℕ) (u : 𝓢(E, F)) (ξ : E) :
    𝓕 ((quadDiffOpCLM ℂ F T ^ n) u) ξ = (-(2 * π) ^ 2 * ⟪ξ, T ξ⟫) ^ n • 𝓕 u ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, fourier_quadDiffOpCLM_apply, ih,
      smul_smul, ← pow_succ']

end VectorValued

/-- Multiplying `𝓕 u` by a power of the exponent `-2π² i ⟪ξ, T ξ⟫ / t` gives a multiple of the
Fourier transform of an iterate of `D_T` on `u`. -/
private theorem pow_mul_fourier_eq (T : E →L[ℝ] E) (u : 𝓢(E, ℂ)) (t : ℝ) (n : ℕ) (ξ : E) :
    (((-(2 * π ^ 2 * ⟪ξ, T ξ⟫ / t) : ℝ) : ℂ) * I) ^ n * 𝓕 u ξ =
      (I / (2 * t)) ^ n * 𝓕 ((quadDiffOpCLM ℂ ℂ T ^ n) u) ξ := by
  have hz : ((-(2 * π ^ 2 * ⟪ξ, T ξ⟫ / t) : ℝ) : ℂ) * I =
      I / (2 * t) * ((-(2 * π) ^ 2 * ⟪ξ, T ξ⟫ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [fourier_quadDiffOpCLM_pow_apply, hz, mul_pow, mul_assoc, Complex.real_smul, ofReal_pow]

/-- **The expansion of `exp (i D_T / (2t))` at the origin.** The integral of
`exp (-2π² i ⟪ξ, T ξ⟫ / t) 𝓕 u(ξ)` differs from `∑_{ν<n} (i/(2t))^ν/ν! · D_T^ν u(0)` by at most
`(2t)^{-n}/n! · ∫ |𝓕 (D_T^n u)|`. -/
theorem norm_integral_cexp_inner_mul_fourier_sub_sum_le (T : E →L[ℝ] E) (u : 𝓢(E, ℂ)) (n : ℕ)
    {t : ℝ} (ht : 0 < t) :
    ‖(∫ ξ, cexp (((-(2 * π ^ 2 * ⟪ξ, T ξ⟫ / t) : ℝ) : ℂ) * I) * 𝓕 u ξ) -
        ∑ ν ∈ range n, (I / (2 * t)) ^ ν / (ν ! : ℂ) * (quadDiffOpCLM ℂ ℂ T ^ ν) u 0‖ ≤
      (2 * t)⁻¹ ^ n / (n ! : ℝ) * ∫ ξ, ‖𝓕 ((quadDiffOpCLM ℂ ℂ T ^ n) u) ξ‖ := by
  let z : E → ℂ := fun ξ ↦ ((-(2 * π ^ 2 * ⟪ξ, T ξ⟫ / t) : ℝ) : ℂ) * I
  have hzre (ξ) : (z ξ).re ≤ 0 := by simp only [z, re_ofReal_mul, I_re, mul_zero, le_refl]
  have hpow (ν : ℕ) (ξ) : z ξ ^ ν / (ν ! : ℂ) * 𝓕 u ξ =
      (I / (2 * t)) ^ ν / (ν ! : ℂ) * 𝓕 ((quadDiffOpCLM ℂ ℂ T ^ ν) u) ξ := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, pow_mul_fourier_eq T u t ν ξ]
  have hintF (v : 𝓢(E, ℂ)) : Integrable fun ξ ↦ 𝓕 v ξ := (𝓕 v).integrable
  have hint : Integrable fun ξ ↦ cexp (z ξ) * 𝓕 u ξ :=
    (hintF u).mono (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun ξ ↦ by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul])
  have hterm (ν : ℕ) : Integrable fun ξ ↦ z ξ ^ ν / (ν ! : ℂ) * 𝓕 u ξ := by
    simpa only [hpow] using (hintF ((quadDiffOpCLM ℂ ℂ T ^ ν) u)).const_mul _
  have hval (ν : ℕ) : (I / (2 * t)) ^ ν / (ν ! : ℂ) * (quadDiffOpCLM ℂ ℂ T ^ ν) u 0 =
      ∫ ξ, z ξ ^ ν / (ν ! : ℂ) * 𝓕 u ξ := by
    simp only [hpow, integral_const_mul, integral_fourier_eq]
  have hnorm : ‖I / (2 * t : ℂ)‖ = (2 * t)⁻¹ := by
    rw [norm_div, norm_I, norm_mul, norm_real, Real.norm_of_nonneg ht.le, norm_ofNat, one_div]
  simp only [hval]
  rw [← integral_finsetSum _ fun ν _ ↦ hterm ν,
    ← integral_sub hint (integrable_finsetSum _ fun ν _ ↦ hterm ν), ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hintF _).norm.const_mul _) (Eventually.of_forall fun ξ ↦ ?_)
  calc ‖cexp (z ξ) * 𝓕 u ξ - ∑ ν ∈ range n, z ξ ^ ν / (ν ! : ℂ) * 𝓕 u ξ‖
      = ‖cexp (z ξ) - ∑ ν ∈ range n, z ξ ^ ν / (ν ! : ℂ)‖ * ‖𝓕 u ξ‖ := by
        rw [← Finset.sum_mul, ← sub_mul, norm_mul]
    _ ≤ ‖z ξ‖ ^ n / (n ! : ℝ) * ‖𝓕 u ξ‖ :=
        mul_le_mul_of_nonneg_right
          (Complex.norm_exp_sub_sum_range_le_of_re_nonpos (z ξ) n (hzre ξ)) (norm_nonneg _)
    _ = ‖z ξ ^ n / (n ! : ℂ) * 𝓕 u ξ‖ := by
        rw [norm_mul (z ξ ^ n / _), norm_div, norm_pow, Complex.norm_natCast]
    _ = (2 * t)⁻¹ ^ n / (n ! : ℝ) * ‖𝓕 ((quadDiffOpCLM ℂ ℂ T ^ n) u) ξ‖ := by
        rw [hpow, norm_mul, norm_div, norm_pow, Complex.norm_natCast, hnorm]

end Fourier

end SchwartzMap
