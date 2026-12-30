/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Jacobi.Basic
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.Matrix.EuclideanLin.OrthonormalColumns
import TauCeti.LinearAlgebra.Matrix.Arnoldi

/-!
# Spectral reconstruction for real Jacobi matrices

Every strictly decreasing sequence of real numbers `lam : Fin (n + 1) → ℝ` and every strictly
positive probability vector `q : Fin (n + 1) → ℝ` (`∑ k, q k = 1`) arise as the ordered
eigenvalues and spectral weights of a symmetric tridiagonal Jacobi matrix with strictly positive
subdiagonal entries.

The construction applies the Lanczos process to `diagonal lam` and the vector `(√(q k))_k`.
Its Krylov vectors are the weighted Vandermonde vectors `w m k = √(q k) * lam k ^ m`.
Their linear independence gives an orthonormal Lanczos basis and a symmetric tridiagonal matrix
with positive subdiagonal. Its first basis vector is `(√(q k))_k`, recovering the spectral weights.

## Main results

* `TauCeti.exists_jacobiEigenvalues_eq_and_jacobiSpectralWeight_eq`: surjectivity of the
  spectral-data map `(a, b) ↦ (jacobiEigenvalues a b, jacobiSpectralWeight a b)` from
  positive-subdiagonal Jacobi matrices onto strictly decreasing spectra and strictly positive
  probability weights.

This module extracts and adapts the formalization from
[TauCetiProject/TauCeti#43456](https://github.com/TauCetiProject/TauCeti/pull/43456).

## References

* I. Dumitriu, A. Edelman, *Matrix models for beta ensembles*, J. Math. Phys. 43 (2002),
  5830–5847.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §4.5.1.
-/

public section

noncomputable section

open Matrix Finset InnerProductSpace
open scoped RealInnerProductSpace

namespace TauCeti

variable {n : ℕ}

/-- The weighted Vandermonde vectors `w m k = √(q k) * lam k ^ m`. -/
private def spectralVandermondeVec (lam q : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k => Real.sqrt (q k) * lam k ^ m.val

private theorem linearIndependent_spectralVandermondeVec {lam q : Fin (n + 1) → ℝ}
    (hlam : Function.Injective lam) (hq : ∀ k, 0 < q k) :
    LinearIndependent ℝ (spectralVandermondeVec lam q) := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (fun k => Real.sqrt (q k)) * Matrix.vandermonde lam
  have hMdet : M.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun k _ => (Real.sqrt_pos.mpr (hq k)).ne')
      (Matrix.det_vandermonde_ne_zero_iff.mpr hlam)
  have hCols := Matrix.linearIndependent_cols_of_det_ne_zero hMdet
  have hcolumns :
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toLinearMap ∘ M.col =
        spectralVandermondeVec lam q := by
    funext m
    ext k
    simp [spectralVandermondeVec, M, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  rw [← hcolumns]
  exact hCols.map' _ (by simp)

private theorem finrank_krylov_diagonal_sqrt {lam q : Fin (n + 1) → ℝ}
    (hlam : Function.Injective lam) (hq : ∀ k, 0 < q k) :
    Module.finrank ℝ (Matrix.krylov (Matrix.diagonal lam) (fun k => Real.sqrt (q k))
      (n + 1)) = n + 1 := by
  let w := spectralVandermondeVec lam q
  have hw_li : LinearIndependent ℝ w := linearIndependent_spectralVandermondeVec hlam hq
  let A := Matrix.diagonal lam
  let v : Fin (n + 1) → ℝ := fun k => Real.sqrt (q k)
  have hseq : (fun i : Fin (n + 1) => (A ^ i.val) *ᵥ v) =
      fun i => (w i).ofLp := by
    funext i
    ext j
    simp [A, v, w, spectralVandermondeVec, Matrix.diagonal_pow,
      Matrix.mulVec_diagonal, mul_comm]
  have hkrylov_li : LinearIndependent ℝ (fun i : Fin (n + 1) => (A ^ i.val) *ᵥ v) := by
    rw [hseq]
    exact hw_li.map' (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toLinearMap (by simp)
  have h := (Matrix.linearIndependent_pow_mulVec_iff A v).mp hkrylov_li
  rw [Fintype.card_fin] at h
  exact le_antisymm (Matrix.finrank_krylov_le A v (n + 1)) h

private theorem spectralWeight_eq_of_orthogonal_conjugation
    {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ} {lam q : Fin (n + 1) → ℝ}
    (hb : ∀ k, b k ≠ 0) (hlam : jacobiEigenvalues a b = lam)
    (hq : ∀ k, 0 ≤ q k) (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hQQT : Q * Qᵀ = 1) (hJ : symmJacobi a b = Qᵀ * Matrix.diagonal lam * Q)
    (hQzero : ∀ i, Q i 0 = Real.sqrt (q i)) :
    jacobiSpectralWeight a b = q := by
  funext k
  let vk : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun i => Q k i
  have hvk_col : ⇑vk = (Qᵀ).col k := by
    funext i
    simp [vk, Matrix.col_apply]
  have hQvk : Q *ᵥ ⇑vk = Pi.single k 1 := by
    rw [hvk_col, ← Matrix.col_mul_eq_mulVec_col, hQQT]
    ext i
    simp [Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hvk_norm : ‖vk‖ = 1 := by
    have hvk_eq : WithLp.toLp 2 ((Qᵀ).col k) = vk := by
      ext i
      exact (congrFun hvk_col i).symm
    have horth : (Qᵀ)ᴴ * Qᵀ = 1 := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQQT
    have hcols := (Matrix.orthonormal_toLp_col_iff (S := Qᵀ)).mpr horth
    simpa only [hvk_eq] using hcols.1 k
  have hvk_eig : symmJacobi a b *ᵥ ⇑vk = jacobiEigenvalues a b k • ⇑vk := by
    rw [hlam, hJ]
    rw [← mulVec_mulVec, hQvk, ← mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_one]
    ext i
    simp [vk, mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [jacobiSpectralWeight_eq_sq_eigenvector hb k hvk_norm hvk_eig]
  change (Q k 0) ^ 2 = q k
  rw [hQzero, Real.sq_sqrt (hq k)]

/-- **Spectral reconstruction for Jacobi matrices**: every strictly decreasing tuple of eigenvalues
`lam` and positive spectral weight vector `q` summing to `1` are realized by a Jacobi matrix with
strictly positive subdiagonal entries. -/
theorem exists_jacobiEigenvalues_eq_and_jacobiSpectralWeight_eq
    {lam q : Fin (n + 1) → ℝ}
    (hlam : StrictAnti lam) (hq : ∀ k, 0 < q k) (hsum : ∑ k, q k = 1) :
    ∃ (a : Fin (n + 1) → ℝ) (b : Fin n → ℝ),
      (∀ k, 0 < b k) ∧
      jacobiEigenvalues a b = lam ∧
      jacobiSpectralWeight a b = q := by
  let A := Matrix.diagonal lam
  let v : Fin (n + 1) → ℝ := fun k => Real.sqrt (q k)
  have hrank : Module.finrank ℝ (Matrix.krylov A v (n + 1)) = n + 1 :=
    finrank_krylov_diagonal_sqrt hlam.injective hq
  let H := Matrix.lanczosMatrix A v (n + 1)
  let Q := Matrix.arnoldiBasis A v (n + 1)
  let a : Fin (n + 1) → ℝ := fun i => H i i
  let b : Fin n → ℝ := fun k => H k.succ k.castSucc
  have hb_pos : ∀ k, 0 < b k := by
    intro k
    exact Matrix.lanczosMatrix_apply_pos_of_eq_succ hrank (by simp)
  have hQTQ : Qᵀ * Q = 1 := by
    simpa only [Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.conjTranspose_arnoldiBasis_mul_arnoldiBasis hrank
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  have hH : H = Qᵀ * A * Q := by
    simpa only [H, Q, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.lanczosMatrix_eq A v (n + 1)
  have hHerm : H.IsHermitian := by
    have hA : Aᴴ = A := (Matrix.isHermitian_diagonal lam).eq
    dsimp only [H]
    rw [Matrix.lanczosMatrix_eq]
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hA, Matrix.mul_assoc]
  have hsymm : Hᵀ = H := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hHerm.eq
  have htri := hHerm.isTridiagonal_of_isUpperHessenberg
    (Matrix.lanczosMatrix_isUpperHessenberg A v _)
  have hJ : symmJacobi a b = H :=
    (eq_symmJacobi_of_isSymm_of_isTridiagonal H hsymm htri).symm
  have hJeq : symmJacobi a b = Qᵀ * Matrix.diagonal lam * Q := by
    simpa only [A] using hJ.trans hH
  have hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [v, Real.norm_eq_abs, sq_abs]
      simp_rw [Real.sq_sqrt (hq _).le]
      exact hsum
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hQzero (i : Fin (n + 1)) : Q i 0 = Real.sqrt (q i) := by
    simp [Q, Matrix.lanczosVec_zero, hv, v]
  have hlam_eq : jacobiEigenvalues a b = lam := by
    refine jacobiEigenvalues_eq_of_charpoly_eq hlam.antitone ?_
    rw [hJeq, Matrix.charpoly_mul_comm, ← mul_assoc, hQQT, one_mul, Matrix.charpoly_diagonal]
  exact ⟨a, b, hb_pos, hlam_eq,
    spectralWeight_eq_of_orthogonal_conjugation (fun j => (hb_pos j).ne') hlam_eq
      (fun j => (hq j).le) Q hQQT hJeq hQzero⟩

end TauCeti
