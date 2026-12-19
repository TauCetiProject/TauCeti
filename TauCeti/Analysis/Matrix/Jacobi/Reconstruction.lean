/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Jacobi.Basic
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Ortho
import TauCeti.Analysis.InnerProductSpace.GramSchmidt.Unitriangular
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spectral reconstruction for real Jacobi matrices

Every strictly decreasing sequence of real numbers `lam : Fin (n + 1) → ℝ` and every strictly
positive probability vector `q : Fin (n + 1) → ℝ` (`∑ k, q k = 1`) arise as the ordered
eigenvalues and spectral weights of a symmetric tridiagonal Jacobi matrix with strictly positive
subdiagonal entries.

The construction applies Gram–Schmidt orthonormalization to the weighted Vandermonde vectors
`w m k = √(q k) * lam k ^ m` in `EuclideanSpace ℝ (Fin (n + 1))`. In the resulting orthonormal
basis `e`, multiplication by `diagonal lam` is tridiagonal with strictly positive subdiagonal
entries `b k = ‖gramSchmidt ℝ w (k + 1)‖ / ‖gramSchmidt ℝ w k‖`, and the first basis vector is
`e 0 = w 0 = (√(q k))_k`, which recovers the spectral weights.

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
    (hlam : StrictAnti lam) (hq : ∀ k, 0 < q k) :
    LinearIndependent ℝ (spectralVandermondeVec lam q) := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal (fun k => Real.sqrt (q k)) * Matrix.vandermonde lam
  have hMdet : M.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun k _ => (Real.sqrt_pos.mpr (hq k)).ne')
      (Matrix.det_vandermonde_ne_zero_iff.mpr hlam.injective)
  have hCols := Matrix.linearIndependent_cols_of_det_ne_zero hMdet
  have hVec : LinearIndependent ℝ
      ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toLinearMap ∘ M.col) :=
    hCols.map' _ (by simp)
  have hcolumns :
      (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).symm.toLinearMap ∘ M.col =
        spectralVandermondeVec lam q := by
    funext m
    ext k
    simp [spectralVandermondeVec, M, Matrix.diagonal_mul, Matrix.vandermonde_apply]
  simpa only [hcolumns] using hVec

private theorem diagMul_spectralVandermondeVec (lam q : Fin (n + 1) → ℝ) (k : Fin n) :
    (Matrix.diagonal lam).toEuclideanLin (spectralVandermondeVec lam q k.castSucc) =
      spectralVandermondeVec lam q k.succ := by
  ext r
  simp only [Matrix.toLpLin_apply, Matrix.mulVec_diagonal, spectralVandermondeVec,
    WithLp.ofLp_toLp, Fin.val_castSucc, Fin.val_succ, pow_succ]
  ring

private theorem diagMul_mem_span_Iic (lam q : Fin (n + 1) → ℝ) (m : Fin n)
    {u : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u ∈ Submodule.span ℝ (spectralVandermondeVec lam q '' Set.Iic m.castSucc)) :
    (Matrix.diagonal lam).toEuclideanLin u ∈
      Submodule.span ℝ (spectralVandermondeVec lam q '' Set.Iic m.succ) := by
  apply (Submodule.image_span_subset (Matrix.diagonal lam).toEuclideanLin
    (spectralVandermondeVec lam q '' Set.Iic m.castSucc) _).2 ?_ ⟨u, hu, rfl⟩
  rintro _ ⟨j, hj, rfl⟩
  let j' : Fin n := ⟨j.val, lt_of_le_of_lt hj m.isLt⟩
  have hjcast : j'.castSucc = j := Fin.ext rfl
  rw [← hjcast, diagMul_spectralVandermondeVec]
  exact Submodule.subset_span ⟨j'.succ, Nat.succ_le_succ hj, rfl⟩

private theorem gramSchmidt_inner_diagMul_eq_zero_of_gap {lam q : Fin (n + 1) → ℝ}
    (i j : Fin (n + 1)) (hij : i.val + 1 < j.val) :
    ⟪gramSchmidtNormed ℝ (spectralVandermondeVec lam q) j,
      (Matrix.diagonal lam).toEuclideanLin
        (gramSchmidtNormed ℝ (spectralVandermondeVec lam q) i)⟫ = 0 := by
  let w := spectralVandermondeVec lam q
  let e := gramSchmidtNormed ℝ w
  let i' : Fin n := ⟨i.val, by omega⟩
  have hi_eq : i = i'.castSucc := Fin.ext rfl
  have hei : e i ∈ Submodule.span ℝ (w '' Set.Iic i'.castSucc) := by
    rw [← span_gramSchmidt_Iic ℝ w i'.castSucc, ← span_gramSchmidtNormed w, hi_eq]
    exact Submodule.subset_span ⟨i'.castSucc, Set.mem_Iic.mpr le_rfl, rfl⟩
  have hsub : Set.Iic i'.succ ⊆ Set.Iio j := fun x hx => by
    simp only [Set.mem_Iic, Set.mem_Iio, Fin.le_def, Fin.lt_def, Fin.val_succ, i'] at hx ⊢
    omega
  rw [gramSchmidtNormed, inner_smul_left,
    Submodule.inner_left_of_mem_orthogonal
      (Submodule.span_mono (Set.image_mono hsub) (diagMul_mem_span_Iic lam q i' hei))
      (gramSchmidt_mem_orthogonal_span_Iio _ j), mul_zero]

private theorem subdiagonal_pos_gramSchmidt {lam q : Fin (n + 1) → ℝ}
    (hw_li : LinearIndependent ℝ (spectralVandermondeVec lam q)) (k : Fin n) :
    0 < ⟪gramSchmidtNormed ℝ (spectralVandermondeVec lam q) k.succ,
          (Matrix.diagonal lam).toEuclideanLin
            (gramSchmidtNormed ℝ (spectralVandermondeVec lam q) k.castSucc)⟫ := by
  let w := spectralVandermondeVec lam q
  let e := gramSchmidtNormed ℝ w
  let T := (Matrix.diagonal lam).toEuclideanLin
  have hgne : gramSchmidt ℝ w k.castSucc ≠ 0 := gramSchmidt_ne_zero k.castSucc hw_li
  have hgne' : gramSchmidt ℝ w k.succ ≠ 0 := gramSchmidt_ne_zero k.succ hw_li
  have hrem := sub_gramSchmidt_mem_span_Iio (𝕜 := ℝ) w k.castSucc
  have hTrem : T (w k.castSucc - gramSchmidt ℝ w k.castSucc) ∈
      Submodule.span ℝ (w '' Set.Iio k.succ) := by
    rcases k with ⟨kv, hkv⟩
    cases kv with
    | zero =>
        have hemp : Set.Iio (⟨0, hkv⟩ : Fin n).castSucc = ∅ := by ext x; simp
        rw [hemp, Set.image_empty, Submodule.span_empty, Submodule.mem_bot] at hrem
        rw [hrem, map_zero]
        exact Submodule.zero_mem _
    | succ kv' =>
        have hsub : Set.Iio (⟨kv' + 1, hkv⟩ : Fin n).castSucc =
            Set.Iic (⟨kv', by omega⟩ : Fin n).castSucc := by
          ext x
          simp only [Set.mem_Iio, Set.mem_Iic, Fin.lt_def, Fin.le_def, Fin.val_castSucc]
          omega
        have hsub2 : Set.Iic (⟨kv', by omega⟩ : Fin n).succ ⊆
            Set.Iio (⟨kv' + 1, hkv⟩ : Fin n).succ := fun x hx => by
          simp only [Set.mem_Iic, Set.mem_Iio, Fin.le_def, Fin.lt_def, Fin.val_succ] at hx ⊢
          omega
        rw [hsub] at hrem
        exact Submodule.span_mono (Set.image_mono hsub2)
          (diagMul_mem_span_Iic lam q ⟨kv', by omega⟩ hrem)
  have hstep1 : ⟪e k.succ, T (gramSchmidt ℝ w k.castSucc)⟫ = ⟪e k.succ, w k.succ⟫ := by
    have hdiff : w k.succ - T (gramSchmidt ℝ w k.castSucc) =
        T (w k.castSucc - gramSchmidt ℝ w k.castSucc) := by
      rw [map_sub, diagMul_spectralVandermondeVec]
    have h0 : ⟪e k.succ, w k.succ - T (gramSchmidt ℝ w k.castSucc)⟫ = 0 := by
      rw [hdiff]
      -- Expose the normalized Gram-Schmidt vector named by `e`.
      change ⟪gramSchmidtNormed ℝ w k.succ, _⟫ = 0
      rw [gramSchmidtNormed, inner_smul_left,
        Submodule.inner_left_of_mem_orthogonal hTrem
          (gramSchmidt_mem_orthogonal_span_Iio w k.succ), mul_zero]
    linarith [inner_sub_right (𝕜 := ℝ) (e k.succ) (w k.succ) (T (gramSchmidt ℝ w k.castSucc))]
  have hstep2 : ⟪e k.succ, w k.succ⟫ = ‖gramSchmidt ℝ w k.succ‖ := by
    exact InnerProductSpace.inner_gramSchmidtNormed_eq_norm (𝕜 := ℝ) w k.succ
  have hval : ⟪e k.succ, T (e k.castSucc)⟫ =
      ‖gramSchmidt ℝ w k.castSucc‖⁻¹ * ‖gramSchmidt ℝ w k.succ‖ := by
    -- Expand the normalized Gram-Schmidt vector so linearity can pull out its norm factor.
    change ⟪e k.succ, T (‖gramSchmidt ℝ w k.castSucc‖⁻¹ • gramSchmidt ℝ w k.castSucc)⟫ = _
    rw [map_smul, inner_smul_right, hstep1, hstep2]
  rw [hval]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hgne)) (norm_pos_iff.mpr hgne')

private theorem gramSchmidt_tridiagonal {lam q : Fin (n + 1) → ℝ} (i j : Fin (n + 1)) :
    ⟪gramSchmidtNormed ℝ (spectralVandermondeVec lam q) i,
      (Matrix.diagonal lam).toEuclideanLin
        (gramSchmidtNormed ℝ (spectralVandermondeVec lam q) j)⟫ =
      symmJacobi
        (fun r => ⟪gramSchmidtNormed ℝ (spectralVandermondeVec lam q) r,
          (Matrix.diagonal lam).toEuclideanLin
            (gramSchmidtNormed ℝ (spectralVandermondeVec lam q) r)⟫)
        (fun k => ⟪gramSchmidtNormed ℝ (spectralVandermondeVec lam q) k.succ,
          (Matrix.diagonal lam).toEuclideanLin
            (gramSchmidtNormed ℝ (spectralVandermondeVec lam q) k.castSucc)⟫)
        i j := by
  let w := spectralVandermondeVec lam q
  let e := gramSchmidtNormed ℝ w
  let T := (Matrix.diagonal lam).toEuclideanLin
  have hT_symm : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫ :=
    isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_diagonal lam)
  have hT_inner_symm (x y) : ⟪e x, T (e y)⟫ = ⟪e y, T (e x)⟫ :=
    (hT_symm (e x) (e y)).symm.trans (real_inner_comm _ _)
  by_cases hij : i = j
  · subst hij; simp
  · by_cases h1 : j.val = i.val + 1
    · let k : Fin n := ⟨i.val, by omega⟩
      have hi' : i = k.castSucc := Fin.ext rfl
      have hj' : j = k.succ := Fin.ext (by simp [k, h1])
      rw [hi', hj', symmJacobi_apply_castSucc_succ]
      exact (hT_symm (e k.castSucc) (e k.succ)).symm.trans (real_inner_comm _ _)
    · by_cases h2 : i.val = j.val + 1
      · let k : Fin n := ⟨j.val, by omega⟩
        have hj' : j = k.castSucc := Fin.ext rfl
        have hi' : i = k.succ := Fin.ext (by simp [k, h2])
        rw [hi', hj', symmJacobi_apply_succ_castSucc]
      · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · rw [symmJacobi_apply_of_add_one_lt_right _ _ (by omega)]
          rw [hT_inner_symm i j]
          exact gramSchmidt_inner_diagMul_eq_zero_of_gap i j (by omega)
        · rw [symmJacobi_apply_of_add_one_lt_left _ _ (by omega)]
          exact gramSchmidt_inner_diagMul_eq_zero_of_gap j i (by omega)

/-- The matrix of Gram-Schmidt vectors has orthonormal columns. -/
private theorem spectralGramSchmidtMatrix_orthogonal {lam q : Fin (n + 1) → ℝ}
    (hw_li : LinearIndependent ℝ (spectralVandermondeVec lam q)) :
    let e := gramSchmidtNormed ℝ (spectralVandermondeVec lam q)
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun k i => e i k
    Qᵀ * Q = 1 := by
  let w := spectralVandermondeVec lam q
  let e := gramSchmidtNormed ℝ w
  let eB : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    gramSchmidtOrthonormalBasis (finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin (n + 1))) w
  have he (i) : eB i = e i :=
    gramSchmidtOrthonormalBasis_apply _ (by
      exact (gramSchmidtNormed_orthonormal hw_li).ne_zero i)
  have hQ_basisMatrix :
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.toMatrix eB =
        Matrix.of (fun k i => e i k) := by
    ext k i
    simp only [Module.Basis.toMatrix_apply, Matrix.of_apply]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v k) (he i)
  have h := OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self
    (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) eB
  rw [hQ_basisMatrix, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  exact h

/-- In the Gram-Schmidt basis, the diagonal multiplication operator is Jacobi tridiagonal. -/
private theorem symmJacobi_eq_gramSchmidt_conjugate (lam q : Fin (n + 1) → ℝ) :
    let e := gramSchmidtNormed ℝ (spectralVandermondeVec lam q)
    let T := (Matrix.diagonal lam).toEuclideanLin
    let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun k i => e i k
    symmJacobi (fun i => ⟪e i, T (e i)⟫)
      (fun k => ⟪e k.succ, T (e k.castSucc)⟫) = Qᵀ * Matrix.diagonal lam * Q := by
  ext i j
  rw [← gramSchmidt_tridiagonal i j, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply, of_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.toLpLin_apply,
    Matrix.mulVec_diagonal, star_trivial]
  refine Finset.sum_congr rfl fun k _ => by ring

/-- A column of the transpose of an orthogonal real matrix has unit norm. -/
private theorem norm_toLp_transpose_col_eq_one
    (Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hQ : Q * Qᵀ = 1)
    (k : Fin (n + 1)) :
    ‖(WithLp.toLp 2 ((Qᵀ).col k) : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := by
  have horth : (Qᵀ)ᴴ * Qᵀ = 1 := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hQ
  have hnorm := Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self horth (Pi.single k (1 : ℝ))
  simpa [Matrix.mulVec_single_one, PiLp.toLp_single, PiLp.norm_single] using hnorm

/-- The first normalized Vandermonde vector is unchanged when the weights sum to one. -/
private theorem gramSchmidtNormed_spectralVandermondeVec_zero
    {lam q : Fin (n + 1) → ℝ} (hq : ∀ k, 0 ≤ q k) (hsum : ∑ k, q k = 1) :
    gramSchmidtNormed ℝ (spectralVandermondeVec lam q) 0 = spectralVandermondeVec lam q 0 := by
  let w := spectralVandermondeVec lam q
  have hnorm0 : ‖w 0‖ = 1 := by
    have hsq : ‖w 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [w, spectralVandermondeVec, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
        Fin.val_zero, pow_zero, mul_one]
      simp_rw [Real.sq_sqrt (hq _)]
      exact hsum
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  exact gramSchmidtNormed_eq_self_of_inner_eq_zero
    (fun j hj => (not_lt_of_ge (Fin.zero_le j) hj).elim) hnorm0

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
  let w := spectralVandermondeVec lam q
  have hw_li : LinearIndependent ℝ w := linearIndependent_spectralVandermondeVec hlam hq
  let e := gramSchmidtNormed ℝ w
  let T := (Matrix.diagonal lam).toEuclideanLin
  let a : Fin (n + 1) → ℝ := fun i => ⟪e i, T (e i)⟫
  let b : Fin n → ℝ := fun k => ⟪e k.succ, T (e k.castSucc)⟫
  have hb_pos : ∀ k, 0 < b k := subdiagonal_pos_gramSchmidt hw_li
  let Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun k i => e i k
  have hQTQ : Qᵀ * Q = 1 := spectralGramSchmidtMatrix_orthogonal hw_li
  have hQQT : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQTQ
  have hJeq : symmJacobi a b = Qᵀ * Matrix.diagonal lam * Q :=
    symmJacobi_eq_gramSchmidt_conjugate lam q
  have hlam_eq : jacobiEigenvalues a b = lam := by
    refine jacobiEigenvalues_eq_of_charpoly_eq hlam.antitone ?_
    rw [hJeq, Matrix.charpoly_mul_comm, ← mul_assoc, hQQT, one_mul, Matrix.charpoly_diagonal]
  refine ⟨a, b, hb_pos, hlam_eq, funext fun k => ?_⟩
  let vk : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun i => e i k
  have hvk_col : ⇑vk = (Qᵀ).col k := by
    funext i
    simp [vk, Q, Matrix.col_apply, Matrix.of_apply]
  have hQvk : Q *ᵥ ⇑vk = Pi.single k 1 := by
    rw [hvk_col, ← Matrix.col_mul_eq_mulVec_col, hQQT]
    ext i
    simp [Matrix.col_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hvk_norm : ‖vk‖ = 1 := by
    have hvk_eq : WithLp.toLp 2 ((Qᵀ).col k) = vk := by
      ext i
      exact (congrFun hvk_col i).symm
    simpa only [hvk_eq] using norm_toLp_transpose_col_eq_one Q hQQT k
  have hvk_eig : symmJacobi a b *ᵥ ⇑vk = jacobiEigenvalues a b k • ⇑vk := by
    rw [hlam_eq, hJeq]
    rw [← mulVec_mulVec, hQvk, ← mulVec_mulVec, Matrix.diagonal_mulVec_single, mul_one]
    ext i
    simp [Q, vk, mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [jacobiSpectralWeight_eq_sq_eigenvector (fun j => (hb_pos j).ne') k hvk_norm hvk_eig]
  have hv0 : vk 0 = Real.sqrt (q k) := by
    -- Expose the underlying Pi coordinate of the EuclideanSpace vector.
    change (gramSchmidtNormed ℝ (spectralVandermondeVec lam q) 0).ofLp k = _
    rw [gramSchmidtNormed_spectralVandermondeVec_zero (fun k => (hq k).le) hsum]
    simp only [spectralVandermondeVec, WithLp.ofLp_toLp, Fin.val_zero, pow_zero, mul_one]
  rw [hv0, Real.sq_sqrt (hq k).le]

end TauCeti
