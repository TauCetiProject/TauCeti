/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.HoffmanWielandt.Basic
public import TauCeti.Analysis.InnerProductSpace.HoffmanWielandt.Singular
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
import TauCeti.Topology.MetricSpace.Lipschitz.Basic

/-!
# The Hoffman–Wielandt inequality for Hermitian matrices

For Hermitian `n × n` matrices `A` and `B` over `ℝ` or `ℂ`, with eigenvalues
`λ₁(A) ≥ ⋯ ≥ λₙ(A)` and `λ₁(B) ≥ ⋯ ≥ λₙ(B)` listed in decreasing order with multiplicity, the
**Hoffman–Wielandt inequality** bounds the Euclidean distance between the sorted spectra by the
Frobenius distance between the matrices:

`∑ᵢ (λᵢ(A) - λᵢ(B))² ≤ ‖A - B‖_F²`.

This is the matrix form of the operator inequality
`LinearMap.IsSymmetric.sum_sq_eigenvalues_sub_le_sum_sq_norm_apply`, applied to
`Matrix.toEuclideanLin A` and `Matrix.toEuclideanLin B` in the standard orthonormal basis. The
Frobenius norm is Mathlib's `Matrix.frobeniusNormedAddCommGroup`, available through
`open scoped Matrix.Norms.Frobenius`.

Combined with the Cauchy–Schwarz inequality it shows that integrals of Lipschitz functions
against empirical spectral measures are Lipschitz in the matrix: if `f` is `K`-Lipschitz, then

`‖∫ f dL_A - ∫ f dL_B‖ ≤ K ‖A - B‖_F / √n`.

This is the deterministic estimate behind truncation and concentration arguments for random
matrices: a perturbation of small Frobenius norm hardly moves linear spectral statistics, and the
map `A ↦ ∫ f dL_A` is a Lipschitz function of the matrix entries.

## Main results

* `Matrix.IsHermitian.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq`: the Hoffman–Wielandt
  inequality `∑ᵢ (λᵢ(A) - λᵢ(B))² ≤ ‖A - B‖_F²`.
* `Matrix.IsHermitian.abs_eigenvalues₀_sub_le_frobenius_norm_sub` and
  `Matrix.IsHermitian.abs_iSup_eigenvalues_sub_le_frobenius_norm_sub`: each sorted eigenvalue,
  and the largest eigenvalue, moves by at most `‖A - B‖_F`.
* `Matrix.sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq`: the rectangular
  singular-value Hoffman–Wielandt inequality.
* `Matrix.norm_integral_spectralMeasure_sub_integral_spectralMeasure_le`: for a `K`-Lipschitz
  `f`, `‖∫ f dL_A - ∫ f dL_B‖ ≤ K ‖A - B‖_F / √n`.

## References

* A. J. Hoffman, H. W. Wielandt, *The variation of the spectrum of a normal matrix*, Duke Math. J.
  **20** (1953), 37–39.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Lemma 2.1.19 and §2.3.1.
-/

public section

open Module (finrank)
open MeasureTheory
open scoped Matrix.Norms.Frobenius NNReal

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] {A B : Matrix n n 𝕜}

/-- **The singular-value Hoffman–Wielandt inequality** for same-shaped rectangular matrices:
the squared distance between any initial segment of their ordered singular values is bounded
by the squared Frobenius norm of their difference. Singular values beyond either dimension
are zero, so the segment length is unrestricted. -/
theorem sum_sq_singularValues_toEuclideanLin_sub_le_frobenius_norm_sub_sq
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] {𝕜 : Type*} [RCLike 𝕜]
    (A B : Matrix m n 𝕜) {k : ℕ} :
    ∑ i : Fin k,
        ((Matrix.toEuclideanLin A).singularValues i -
          (Matrix.toEuclideanLin B).singularValues i) ^ 2 ≤ ‖A - B‖ ^ 2 := by
  have hF := (Matrix.frobenius_toEuclideanLin (A - B)).symm
  simpa only [← map_sub, ← hF] using
    LinearMap.sum_sq_singularValues_sub_le_sq_frobenius_apply_sub
      (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B) (k := k)

/-- **The Hoffman–Wielandt inequality** for Hermitian matrices: the squared Euclidean distance
between the decreasingly sorted spectra is at most the squared Frobenius norm `‖A - B‖_F²`. -/
theorem IsHermitian.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ∑ i, (hA.eigenvalues₀ i - hB.eigenvalues₀ i) ^ 2 ≤ ‖A - B‖ ^ 2 := by
  let e := EuclideanSpace.basisFun n 𝕜
  -- The Frobenius norm of `A - B` is the Frobenius seminorm of its Euclidean operator.
  have hF := (Matrix.frobenius_toEuclideanLin (A - B)).symm
  rw [hF, TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply e]
  -- Unfold only the sorted enumeration to use its defining operator-level API.
  simp only [IsHermitian.eigenvalues₀]
  simpa only [map_sub, LinearMap.sub_apply] using
    LinearMap.IsSymmetric.sum_sq_eigenvalues_sub_le_sum_sq_norm_apply
      (isSymmetric_toEuclideanLin_iff.mpr hA) (isSymmetric_toEuclideanLin_iff.mpr hB)
      finrank_euclideanSpace e

/-- Each sorted eigenvalue of a Hermitian matrix moves by at most the Frobenius norm of a
Hermitian perturbation: `|λₖ(A) - λₖ(B)| ≤ ‖A - B‖_F`. -/
theorem IsHermitian.abs_eigenvalues₀_sub_le_frobenius_norm_sub (hA : A.IsHermitian)
    (hB : B.IsHermitian) (k : Fin (Fintype.card n)) :
    |hA.eigenvalues₀ k - hB.eigenvalues₀ k| ≤ ‖A - B‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs]
  exact (Finset.single_le_sum (fun i _ ↦ sq_nonneg (hA.eigenvalues₀ i - hB.eigenvalues₀ i))
    (Finset.mem_univ k)).trans (hA.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hB)

/-- The largest eigenvalue `⨆ i, λᵢ` of a Hermitian matrix moves by at most the Frobenius norm
of a Hermitian perturbation: `|λ_max(A) - λ_max(B)| ≤ ‖A - B‖_F`. -/
theorem IsHermitian.abs_iSup_eigenvalues_sub_le_frobenius_norm_sub (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    |(⨆ i, hA.eigenvalues i) - ⨆ i, hB.eigenvalues i| ≤ ‖A - B‖ := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp only [Real.iSup_of_isEmpty, sub_zero, abs_zero, norm_nonneg]
  -- On Hermitian matrices each eigenvalue is `1`-Lipschitz, hence so is their maximum.
  have h := TauCeti.lipschitzWith_finset_sup'_apply (X := {A : Matrix n n 𝕜 // A.IsHermitian})
    Finset.univ_nonempty (K := fun _ ↦ 1) (f := fun i A ↦ A.property.eigenvalues i) fun i _ ↦
      LipschitzWith.of_dist_le_mul fun A B ↦ by
        simpa only [← eigenvalues₀_equivOfCardEq_symm, Subtype.dist_eq, dist_eq_norm,
          Real.norm_eq_abs, NNReal.coe_one, one_mul] using
          A.property.abs_eigenvalues₀_sub_le_frobenius_norm_sub B.property _
  simpa only [Finset.sup_const Finset.univ_nonempty, Finset.sup'_univ_eq_ciSup, Subtype.dist_eq,
    dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul] using h.dist_le_mul ⟨A, hA⟩ ⟨B, hB⟩

/-- Integrals of a `K`-Lipschitz function against empirical spectral measures are Lipschitz in
the matrix: `‖∫ f dL_A - ∫ f dL_B‖ ≤ K ‖A - B‖_F / √n`, for Hermitian `A` and `B` of size `n`. -/
theorem norm_integral_spectralMeasure_sub_integral_spectralMeasure_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nonempty n] (hA : A.IsHermitian)
    (hB : B.IsHermitian) {K : ℝ≥0} {f : ℝ → E} (hf : LipschitzWith K f) :
    ‖∫ x, f x ∂(A.spectralMeasure hA : Measure ℝ) - ∫ x, f x ∂(B.spectralMeasure hB : Measure ℝ)‖
      ≤ K * ‖A - B‖ / √(Fintype.card n) := by
  set N : ℝ := (Fintype.card n : ℝ)
  have hN : 0 < N := by simp [N, Fintype.card_pos]
  -- Cauchy–Schwarz turns the Hoffman–Wielandt bound into an `ℓ¹` bound on the sorted spectra.
  have hl1 : ∑ i, |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ≤ √N * ‖A - B‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (A - B)), ← Real.sqrt_mul hN.le]
    refine Real.le_sqrt_of_sq_le ?_
    calc (∑ i, |hA.eigenvalues₀ i - hB.eigenvalues₀ i|) ^ 2
        ≤ (Finset.univ : Finset (Fin (Fintype.card n))).card *
            ∑ i, |hA.eigenvalues₀ i - hB.eigenvalues₀ i| ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ N * ‖A - B‖ ^ 2 := by
        simpa [N, sq_abs] using mul_le_mul_of_nonneg_left
          (hA.sum_sq_eigenvalues₀_sub_le_frobenius_norm_sub_sq hB) hN.le
  rw [integral_spectralMeasure_eq_sum_eigenvalues₀, integral_spectralMeasure_eq_sum_eigenvalues₀,
    ← smul_sub, ← Finset.sum_sub_distrib, norm_smul]
  calc ‖N⁻¹‖ * ‖∑ i, (f (hA.eigenvalues₀ i) - f (hB.eigenvalues₀ i))‖
      ≤ N⁻¹ * ∑ i, K * |hA.eigenvalues₀ i - hB.eigenvalues₀ i| := by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        simpa [← dist_eq_norm, Real.dist_eq] using hf.dist_le_mul _ _
    _ ≤ N⁻¹ * (K * (√N * ‖A - B‖)) := by
        rw [← Finset.mul_sum]
        gcongr
    _ = K * ‖A - B‖ / √N := by
        have hs : √N ^ 2 = N := Real.sq_sqrt hN.le
        field_simp
        rw [hs]
        ring

end Matrix
