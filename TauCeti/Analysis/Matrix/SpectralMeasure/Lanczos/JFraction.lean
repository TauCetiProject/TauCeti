/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Vector
public import TauCeti.Analysis.OrthogonalPolynomials.JFraction
import TauCeti.Analysis.Matrix.Resolvent.Secular
import TauCeti.Analysis.Matrix.SpectralMeasure.Support

/-!
# The J-fraction of the spectral measure of a Hermitian matrix

Let `A` be a Hermitian matrix, `b` a vector, `μ = hA.vectorSpectralMeasure b` the scalar spectral
measure of `A` at `b` and `g = |supp μ|` its number of atoms, the grade of `b`. The recurrence
coefficients `α_j`, `β_j` of the orthogonal polynomials of `μ` are the entries of the Lanczos
matrices of `(A, b)`: `α_j` on the diagonal and `√β_j` beside it
(`Matrix.IsHermitian.lanczosMatrix_eq_map_orthonormalJacobiMatrix`). They are also the coefficients
of the J-fraction

  `1 / (z - α_0 - β_1 / (z - α_1 - β_2 / (z - α_2 - ⋯)))`.

For `k ≤ g` its `k`-th convergent `F_k(z)`, times `‖b‖² = μ(ℝ)`, is the Stieltjes transform
`Σ_i w_i / (z - θ_i)` of the `k`-point Gauss rule at the Ritz values `θ_i`. As `β_g = 0`, the
J-fraction terminates: its `g`-th convergent, times `‖b‖²`, is the Stieltjes transform
`∫ (z - x)⁻¹ dμ(x)` of `μ`, which is the quadratic form `b* (z - A)⁻¹ b` of the resolvent. The
matrix may have repeated eigenvalues, and `b` may have vanishing eigencomponents.

## Main results

* `Matrix.IsHermitian.sum_christoffelNumber_vectorSpectralMeasure_div_eq_convs`:
  `Σ_i w_i / (z - θ_i) = ‖b‖² F_k(z)` for `k ≤ g` and `z` not a Ritz value.
* `Matrix.IsHermitian.integral_inv_sub_vectorSpectralMeasure_eq_convs`:
  `∫ (z - x)⁻¹ dμ(x) = ‖b‖² F_g(z)` for `z` not an atom of `μ`.
* `Matrix.IsHermitian.star_dotProduct_inv_sub_smul_one_mulVec_eq_neg_convs`:
  `b* (A - z)⁻¹ b = -‖b‖² F_g(z)` for `z` not an eigenvalue of `A`.

## References

* G. Meurant, Z. Strakoš, *The Lanczos and conjugate gradient algorithms in finite precision
  arithmetic*, Acta Numerica 15 (2006), 471–542, §2, pp. 480–482.
* T. S. Chihara, *An Introduction to Orthogonal Polynomials*, Gordon and Breach, 1978, Ch. III,
  Theorem 4.3, p. 88.
-/

public section

open Polynomial TauCeti TauCeti.OrthogonalPolynomials

namespace Matrix.IsHermitian

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- **The convergents of the J-fraction of the spectral measure.** For a Hermitian matrix `A`, the
scalar spectral measure `μ` of `A` at `b`, `k` at most the grade `|supp μ|` of `b` and a complex `z`
with `monic μ k (z) ≠ 0`, that is `z` not a Ritz value `θ_i = zeros μ k i`, the Stieltjes transform
`Σ_i w_i / (z - θ_i)` of the `k`-point Gauss rule of `μ` is `‖b‖²` times the `k`-th convergent at
`z` of the J-fraction of the recurrence coefficients of `μ`. -/
theorem sum_christoffelNumber_vectorSpectralMeasure_div_eq_convs (hA : A.IsHermitian) (b : ι → 𝕜)
    {k : ℕ} (hk : k ≤ (hA.vectorSpectralMeasure b).support.ncard) {z : ℂ}
    (hz : aeval z (monic (hA.vectorSpectralMeasure b) k) ≠ 0) :
    ∑ i, (christoffelNumber (hA.vectorSpectralMeasure b) k i : ℂ) /
        (z - zeros (hA.vectorSpectralMeasure b) k i) =
      (‖WithLp.toLp 2 b‖ : ℂ) ^ 2 *
        (jFraction (fun j ↦ (alpha (hA.vectorSpectralMeasure b) j : ℂ))
          (fun j ↦ (beta (hA.vectorSpectralMeasure b) j : ℂ)) z).convs k := by
  simpa using sum_christoffelNumber_div_eq_convs_of_le_encard
    (fun _ ↦ hA.integrable_vectorSpectralMeasure b _)
    ((Nat.cast_le.2 hk).trans (Set.ncard_le_encard _)) hz

/-- **The J-fraction of the spectral measure terminates in its Stieltjes transform.** For a
Hermitian matrix `A`, the scalar spectral measure `μ` of `A` at `b` with `g = |supp μ|` atoms and a
complex `z` with `monic μ g (z) ≠ 0`, that is `z` not an atom of `μ`, `∫ (z - x)⁻¹ dμ(x)` is `‖b‖²`
times the `g`-th convergent at `z` of the J-fraction of the recurrence coefficients of `μ`. For
`b = 0` both sides are `0`. -/
theorem integral_inv_sub_vectorSpectralMeasure_eq_convs (hA : A.IsHermitian) (b : ι → 𝕜) {z : ℂ}
    (hz : aeval z (monic (hA.vectorSpectralMeasure b)
      (hA.vectorSpectralMeasure b).support.ncard) ≠ 0) :
    ∫ x : ℝ, (z - x)⁻¹ ∂hA.vectorSpectralMeasure b =
      (‖WithLp.toLp 2 b‖ : ℂ) ^ 2 *
        (jFraction (fun j ↦ (alpha (hA.vectorSpectralMeasure b) j : ℂ))
          (fun j ↦ (beta (hA.vectorSpectralMeasure b) j : ℂ)) z).convs
            (hA.vectorSpectralMeasure b).support.ncard := by
  simpa using integral_inv_sub_of_encard_eq (fun _ ↦ hA.integrable_vectorSpectralMeasure b _)
    (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq.symm hz

/-- **The resolvent as a terminating J-fraction.** For a Hermitian matrix `A` and `z` outside its
spectrum, the quadratic form `b* (A - z)⁻¹ b` of the resolvent is `-‖b‖²` times the `g`-th
convergent at `z` of the J-fraction of the recurrence coefficients of the scalar spectral measure
`μ` of `A` at `b`, where `g = |supp μ|` is the grade of `b`. -/
theorem star_dotProduct_inv_sub_smul_one_mulVec_eq_neg_convs (hA : A.IsHermitian) (b : ι → 𝕜)
    {z : 𝕜} (hz : z ∉ spectrum 𝕜 A) :
    star b ⬝ᵥ (A - z • 1)⁻¹ *ᵥ b =
      -((‖WithLp.toLp 2 b‖ : 𝕜) ^ 2 *
        (jFraction (fun j ↦ (alpha (hA.vectorSpectralMeasure b) j : 𝕜))
          (fun j ↦ (beta (hA.vectorSpectralMeasure b) j : 𝕜)) z).convs
            (hA.vectorSpectralMeasure b).support.ncard) := by
  have hint (n : ℕ) := hA.integrable_vectorSpectralMeasure b (fun x : ℝ ↦ x ^ n)
  have hg := (hA.finite_support_vectorSpectralMeasure b).cast_ncard_eq.symm
  -- the zeros of `monic μ g` are atoms of `μ`, hence eigenvalues of `A`
  have hz' : aeval z (monic (hA.vectorSpectralMeasure b)
      (hA.vectorSpectralMeasure b).support.ncard) ≠ 0 := fun h ↦ by
    obtain ⟨i, hi⟩ := (aeval_monic_eq_zero_iff_of_le_encard hint hg.ge).1 h
    obtain ⟨j, hj⟩ := hA.support_vectorSpectralMeasure_subset_range_eigenvalues b
      ((mem_roots_monic_iff_mem_support hint hg).1 (zeros_mem_roots_of_le_encard hint hg.ge i))
    exact hA.notMem_spectrum_iff_forall_eigenvalues_ne.1 hz j (by rw [hj]; exact hi)
  have h := integral_inv_sub_of_encard_eq hint hg hz'
  rw [vectorSpectralMeasure_real_univ, RCLike.ofReal_pow] at h
  rw [← h, integral_vectorSpectralMeasure, hA.star_dotProduct_inv_sub_smul_one_mulVec hz,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : ((hA.eigenvectorUnitary : Matrix ι ι 𝕜)ᴴ *ᵥ b) j =
      hA.eigenvectorBasis.repr (WithLp.toLp 2 b) j := by
    simp [mulVec, dotProduct, hA.eigenvectorBasis.repr_apply_apply, PiLp.inner_apply, mul_comm]
  rw [← neg_sub, div_neg, RCLike.real_smul_eq_coe_mul, div_eq_mul_inv, hc]

end Matrix.IsHermitian
