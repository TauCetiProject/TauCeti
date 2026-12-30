/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Lanczos.JFraction
public import TauCeti.Analysis.OrthogonalPolynomials.Pade
import TauCeti.Analysis.Matrix.Resolvent.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.Krylov
import TauCeti.Analysis.Matrix.SpectralMeasure.Support

/-!
# The Lanczos convergents are Padé approximants of the resolvent

Let `A` be a Hermitian matrix, `b` a vector, `μ = hA.vectorSpectralMeasure b` the scalar spectral
measure of `A` at `b` and `g = |supp μ|` its number of atoms, the grade of `b`. For large `z` the
quadratic form of the resolvent has the expansion `b* (z - A)⁻¹ b = Σ_j (b* A^j b) z^(-j-1)`. For
`k ≤ g` the first `k` steps of the Lanczos process for `(A, b)` determine the `k`-th convergent
`‖b‖² F_k(z)` of the J-fraction of `μ`, the Stieltjes transform of the `k`-point Gauss rule at the
Ritz values. The two expansions agree through the power `z^(-2k)`, so this convergent is the Padé
approximant of type `[k - 1/k]` of the resolvent form at infinity. The matrix may have repeated
eigenvalues, and `b` may have vanishing eigencomponents.

The error of the convergent is a resolvent form again. With `p_k = monic μ k`,

  `b* (z - A)⁻¹ b - ‖b‖² F_k(z) = p_k(z)⁻² (p_k(A) b)* (z - A)⁻¹ (p_k(A) b)`.

For positive definite `A` and `z = 0` this is the identity between the energy error of conjugate
gradients and the error of the Gauss rule for `x ↦ x⁻¹`
(`Matrix.IsCGIterate.energyNorm_sub_inv_mulVec_sq_eq_integral_sub_sum`).

## Main results

* `Matrix.IsHermitian.isBakerPade_star_dotProduct_pow_mulVec`: the reversed polynomials of
  `‖b‖² p_{k+1}^{(0)}` and `p_{k+1}` are the Baker approximant `[k/k + 1]` of the power series
  `Σ_j (b* A^j b) w^j`.
* `Matrix.IsHermitian.star_dotProduct_inv_sub_smul_one_mulVec_add_convs`: the error of the `k`-th
  convergent.
* `Matrix.IsHermitian.tendsto_pow_mul_star_dotProduct_inv_sub_smul_one_mulVec_add_convs`: its
  leading term at infinity.

## References

* G. Meurant, Z. Strakoš, *The Lanczos and conjugate gradient algorithms in finite precision
  arithmetic*, Acta Numerica 15 (2006), 471–542, §2, pp. 480–482.
* G. A. Baker and P. Graves-Morris, *Padé Approximants*, 2nd ed., Cambridge University Press, 1996,
  Chapter 5.
-/

public section

open Bornology Filter Polynomial TauCeti TauCeti.OrthogonalPolynomials Topology

namespace Matrix.IsHermitian

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- **The Lanczos convergents are Padé approximants.** For a Hermitian matrix `A` with scalar
spectral measure `μ` at `b` and `k + 1` at most the grade `|supp μ|` of `b`, the reversed
polynomials of `‖b‖² p_{k+1}^{(0)}` and of `p_{k+1} = monic μ (k + 1)` are the numerator and the
denominator of the Baker approximant `[k/k + 1]` of the power series `Σ_j (b* A^j b) w^j`. In the
variable `w = 1/z` this series times `w` is the expansion of `b* (z - A)⁻¹ b` for large `z`, and the
approximant times `w` is `‖b‖²` times the `(k + 1)`-st convergent of the J-fraction of `μ`. -/
theorem isBakerPade_star_dotProduct_pow_mulVec (hA : A.IsHermitian) (b : ι → 𝕜) {k : ℕ}
    (hk : k + 1 ≤ (hA.vectorSpectralMeasure b).support.ncard) :
    PowerSeries.IsBakerPade (PowerSeries.mk fun j ↦ star b ⬝ᵥ (A ^ j) *ᵥ b) k (k + 1)
      ((C (‖WithLp.toLp 2 b‖ ^ 2) * (corecursive (alpha (hA.vectorSpectralMeasure b))
        (beta (hA.vectorSpectralMeasure b)) (k + 1)).reverse).map (algebraMap ℝ 𝕜))
      ((monic (hA.vectorSpectralMeasure b) (k + 1)).reverse.map (algebraMap ℝ 𝕜)) := by
  have h := (isBakerPade_moment_of_le_encard (fun _ ↦ hA.integrable_vectorSpectralMeasure b _)
    ((Nat.cast_le.2 hk).trans (Set.ncard_le_encard _))).map (algebraMap ℝ 𝕜)
  rw [vectorSpectralMeasure_real_univ] at h
  convert h using 1
  ext j
  simp [← hA.integral_pow_vectorSpectralMeasure b j]

/-- **The error of a Lanczos convergent is a resolvent form.** For a Hermitian matrix `A` with
scalar spectral measure `μ` at `b`, `k` at most the grade `|supp μ|` of `b` and `z` neither an
eigenvalue of `A` nor a zero of `p_k = monic μ k`, that is a Ritz value, the quadratic form of
`(A - z)⁻¹` at `b` plus `‖b‖²` times the `k`-th convergent at `z` of the J-fraction of `μ` is
`p_k(z)⁻²` times the quadratic form of `(A - z)⁻¹` at `p_k(A) b`. -/
theorem star_dotProduct_inv_sub_smul_one_mulVec_add_convs (hA : A.IsHermitian) (b : ι → 𝕜) {k : ℕ}
    (hk : k ≤ (hA.vectorSpectralMeasure b).support.ncard) {z : 𝕜} (hz : z ∉ spectrum 𝕜 A)
    (hzk : aeval z (monic (hA.vectorSpectralMeasure b) k) ≠ 0) :
    star b ⬝ᵥ (A - z • 1)⁻¹ *ᵥ b + (‖WithLp.toLp 2 b‖ : 𝕜) ^ 2 *
        (jFraction (fun j ↦ (alpha (hA.vectorSpectralMeasure b) j : 𝕜))
          (fun j ↦ (beta (hA.vectorSpectralMeasure b) j : 𝕜)) z).convs k =
      (aeval z (monic (hA.vectorSpectralMeasure b) k) ^ 2)⁻¹ *
        (star (aeval A (monic (hA.vectorSpectralMeasure b) k) *ᵥ b) ⬝ᵥ
          (A - z • 1)⁻¹ *ᵥ (aeval A (monic (hA.vectorSpectralMeasure b) k) *ᵥ b)) := by
  set μ := hA.vectorSpectralMeasure b with hμ
  -- `z` is not an eigenvalue of `A`, so it is not an atom of `μ`
  have hμz : μ {x : ℝ | (x : 𝕜) = z} = 0 := by
    refine MeasureTheory.measure_mono_null (t := μ.supportᶜ)
      (fun x (hx : (x : 𝕜) = z) hxs ↦ ?_) MeasureTheory.Measure.measure_compl_support
    obtain ⟨j, hj⟩ := hA.support_vectorSpectralMeasure_subset_range_eigenvalues b hxs
    exact hA.notMem_spectrum_iff_forall_eigenvalues_ne.1 hz j (by rw [hj, hx])
  have h := integral_inv_sub_sub_convs_of_le_encard
    (fun _ ↦ hA.integrable_vectorSpectralMeasure b _)
    ((Nat.cast_le.2 hk).trans (Set.ncard_le_encard _)) hμz
    (hA.integrable_vectorSpectralMeasure b _) hzk
  have hneg (x : ℝ) : (z - (x : 𝕜))⁻¹ = -((x : 𝕜) - z)⁻¹ := by rw [← inv_neg, neg_sub]
  simp only [hneg, neg_mul, MeasureTheory.integral_neg, ← hμ, hμ ▸
    hA.vectorSpectralMeasure_real_univ b, RCLike.ofReal_pow] at h
  rw [hA.star_dotProduct_inv_sub_smul_one_mulVec_eq_integral b hz,
    hA.star_dotProduct_inv_sub_smul_one_mulVec_eq_integral _ hz,
    hA.integral_vectorSpectralMeasure_aeval_mulVec, ← hμ, ← neg_inj, neg_add', h,
    ← MeasureTheory.integral_const_mul]
  congr 2
  ext x
  rw [← RCLike.algebraMap_eq_ofReal, aeval_algebraMap_apply_eq_algebraMap_eval,
    RCLike.algebraMap_eq_ofReal, RCLike.norm_ofReal, sq_abs, RCLike.real_smul_eq_coe_mul]
  push_cast
  ring

/-- **The leading term of the error of a Lanczos convergent at infinity.** For a Hermitian matrix
`A` with scalar spectral measure `μ` at `b` and `k` at most the grade `|supp μ|` of `b`, `z^(2k+1)`
times the sum of the quadratic form of `(A - z)⁻¹` at `b` and `‖b‖²` times the `k`-th convergent at
`z` of the J-fraction of `μ` tends to `-h_k` as `z → ∞`, with `h_k = ∫ p_k² dμ` the squared norm of
`p_k = monic μ k`. For `k < |supp μ|` this limit is not `0`, so the expansions of `b* (z - A)⁻¹ b`
and of the convergent in powers of `1/z` agree through `z^(-2k)` and no further. -/
theorem tendsto_pow_mul_star_dotProduct_inv_sub_smul_one_mulVec_add_convs (hA : A.IsHermitian)
    (b : ι → 𝕜) {k : ℕ} (hk : k ≤ (hA.vectorSpectralMeasure b).support.ncard) :
    Tendsto (fun z : 𝕜 ↦ z ^ (2 * k + 1) *
        (star b ⬝ᵥ (A - z • 1)⁻¹ *ᵥ b + (‖WithLp.toLp 2 b‖ : 𝕜) ^ 2 *
          (jFraction (fun j ↦ (alpha (hA.vectorSpectralMeasure b) j : 𝕜))
            (fun j ↦ (beta (hA.vectorSpectralMeasure b) j : 𝕜)) z).convs k))
      (cobounded 𝕜)
      (𝓝 (-(normSq (hA.vectorSpectralMeasure b) (monic (hA.vectorSpectralMeasure b)) k : 𝕜))) := by
  have h := tendsto_pow_mul_integral_inv_sub_sub_convs_of_le_encard (𝕜 := 𝕜)
    (fun _ ↦ hA.integrable_vectorSpectralMeasure b _)
    (hA.finite_support_vectorSpectralMeasure b).isBounded
    ((Nat.cast_le.2 hk).trans (Set.ncard_le_encard _))
  refine h.neg.congr' ?_
  filter_upwards [eventually_all.2 fun i ↦ eventually_ne_cobounded (hA.eigenvalues i : 𝕜)] with z hz
  have hz' : z ∉ spectrum 𝕜 A := hA.notMem_spectrum_iff_forall_eigenvalues_ne.2 fun i ↦ (hz i).symm
  have hneg (x : ℝ) : (z - (x : 𝕜))⁻¹ = -((x : 𝕜) - z)⁻¹ := by rw [← inv_neg, neg_sub]
  rw [hA.star_dotProduct_inv_sub_smul_one_mulVec_eq_integral b hz', vectorSpectralMeasure_real_univ]
  simp only [hneg, MeasureTheory.integral_neg]
  push_cast
  ring

end Matrix.IsHermitian
