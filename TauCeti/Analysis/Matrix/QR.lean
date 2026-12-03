/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan Braams, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The QR factorization

Every `m × n` matrix `A` over `𝕜 = ℝ` or `ℂ` is `Q R` with `Q` unitary and `R` upper trapezoidal
(`R i j = 0` for `j < i`). For `n ≤ m`, keeping the first `n` columns of `Q` and the first `n`
rows of `R` gives a *reduced* QR factorization `A = Q R` with `Qᴴ Q = 1` and `R` upper
triangular of order `n`.

In every reduced QR factorization `Rᴴ R = Aᴴ A`. At full column rank `R` is therefore a
Cholesky factor of the positive definite matrix `Aᴴ A`: it is nonsingular, the columns of `Q`
span the range of `A`, and the factorization with positive real diagonal of `R` is unique. For
real `A`, its `R` is the transpose of the Cholesky factor `TauCeti.cholesky` of `Aᵀ A`.

## Main definitions

* `Matrix.IsReducedQR A Q R`: `Qᴴ Q = 1`, `R` is upper triangular and `A = Q R`.

## Main results

* `Matrix.exists_unitary_mul_upperTrapezoidal`: the full QR factorization, for any shape and
  rank, by Gram–Schmidt orthonormalization of the columns.
* `Matrix.exists_isReducedQR`: the reduced QR factorization, for `n ≤ m`.
* `Matrix.IsReducedQR.gram_and_range`: `Rᴴ R = Aᴴ A`; at rank `n`, `det R ≠ 0` and `Q` and `A`
  have the same range.
* `Matrix.existsUnique_isReducedQR`: at rank `n` the reduced QR factorization with positive real
  diagonal of `R` exists and is unique.
* `Matrix.IsReducedQR.transpose_eq_cholesky`: for real `A` of rank `n`, the factor `R` with
  positive diagonal is the transpose of the Cholesky factor of `Aᵀ A`.

## References

* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Theorems 7.1 and 7.2.
* G. H. Golub and C. F. Van Loan, *Matrix Computations*, 3rd ed., Johns Hopkins University Press,
  1996, Theorems 5.2.1 and 5.2.2.
* Å. Björck, *Numerical Methods for Least Squares Problems*, 2nd ed., SIAM, 2024,
  Theorem 2.2.2.
* The full QR factorization and the uniqueness argument are adapted from
  `exists_unitary_mul_upperTrapezoidal` and `existsUnique_thinQR` in `NASC/DirectMethods/QR.lean`
  of https://github.com/bjbraams/lean-NASC.
-/

public section

open scoped Matrix ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Full QR factorization.** Every `m × n` matrix, of any shape and rank, is a unitary matrix
times an upper trapezoidal one. -/
theorem exists_unitary_mul_upperTrapezoidal {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ Q ∈ unitary (Matrix (Fin m) (Fin m) 𝕜), ∃ R : Matrix (Fin m) (Fin n) 𝕜,
      (∀ (i : Fin m) (j : Fin n), (j : ℕ) < i → R i j = 0) ∧ A = Q * R := by
  let e := EuclideanSpace.basisFun (Fin m) 𝕜
  let g := EuclideanSpace.basisFun (Fin n) 𝕜
  -- Orthonormalize the columns of `A`, padded with zeros to `m` vectors.
  let f (j : Fin m) := if h : j.val < n then A.toEuclideanLin (g ⟨j.val, h⟩) else 0
  have hd : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin m)) = Fintype.card (Fin m) :=
    finrank_euclideanSpace
  let q := InnerProductSpace.gramSchmidtOrthonormalBasis hd f
  let u := LinearIsometryEquiv.refl 𝕜 (EuclideanSpace 𝕜 (Fin m))
  let R := A.toEuclideanLin.toMatrix g.toBasis q.toBasis
  refine ⟨u.toMatrix q.toBasis e.toBasis, u.toMatrix_mem_unitaryGroup q e, R, fun i j hij ↦ ?_, ?_⟩
  · have hf : f ⟨j.val, hij.trans i.isLt⟩ = A.toEuclideanLin (g j) := dite_eq_left j.isLt
    have hR : R i j = q.repr (A.toEuclideanLin (g j)) i := by
      simp only [R, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
      rfl
    rw [hR, ← hf]
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' hd f
      (show (⟨j.val, hij.trans i.isLt⟩ : Fin m) < i from hij)
  · have hQ : u.toMatrix q.toBasis e.toBasis =
        LinearMap.toMatrix q.toBasis e.toBasis LinearMap.id := rfl
    rw [hQ, ← LinearMap.toMatrix_comp, LinearMap.id_comp,
      toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- A *reduced QR factorization* `A = Q R` of an `m × n` matrix: `Q` (of size `m × n`) has
orthonormal columns and `R` (of order `n`) is upper triangular. -/
def IsReducedQR {m : Type*} [Fintype m] {n : ℕ} (A Q : Matrix m (Fin n) 𝕜)
    (R : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  Qᴴ * Q = 1 ∧ R.IsUpperTriangular ∧ A = Q * R

/-- **Reduced QR factorization.** For `n ≤ m` every `m × n` matrix has a reduced QR
factorization: the first `n` columns of `Q` and rows of `R` in a full QR factorization. -/
theorem exists_isReducedQR {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (hnm : n ≤ m) :
    ∃ Q R, IsReducedQR A Q R := by
  obtain ⟨Q, hQ, R, hR, rfl⟩ := exists_unitary_mul_upperTrapezoidal A
  let c : Fin n → Fin m := Fin.castLE hnm
  refine ⟨Q.submatrix id c, R.submatrix c id, ?_, fun i j hij ↦ hR (c i) j hij, ?_⟩
  · have hQQ : Qᴴ * Q = 1 := Unitary.star_mul_self_of_mem hQ
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id, hQQ,
      submatrix_one _ (Fin.castLE_injective hnm)]
  · refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, submatrix_apply, id_eq]
    refine (Fintype.sum_of_injective c (Fin.castLE_injective hnm) _ _ (fun k hk ↦ ?_)
      fun _ ↦ rfl).symm
    have hk' : n ≤ k.val := by
      by_contra h
      exact hk ⟨⟨k, by omega⟩, rfl⟩
    rw [hR k j (j.isLt.trans_le hk'), mul_zero]

section Reduced

variable {m : Type*} [Fintype m] {n : ℕ}

/-- At rank `n`, the Gram matrix `Aᴴ A` of an `m × n` matrix is nonsingular. -/
theorem isUnit_conjTranspose_mul_self_of_rank_eq (A : Matrix m (Fin n) 𝕜) (hA : A.rank = n) :
    IsUnit (Aᴴ * A) := by
  rw [← mulVec_surjective_iff_isUnit, mulVec_surjective_iff_rank_eq_card,
    rank_conjTranspose_mul_self, hA, Fintype.card_fin]

omit [Fintype m] in
/-- At rank `n`, the columns of an `m × n` matrix are linearly independent. -/
theorem mulVec_injective_of_rank_eq [Finite m] (A : Matrix m (Fin n) 𝕜) (hA : A.rank = n) :
    Function.Injective A.mulVec := by
  have := Fintype.ofFinite m
  have h := mulVec_injective_iff_isUnit.2 (isUnit_conjTranspose_mul_self_of_rank_eq A hA)
  refine (injective_iff_map_eq_zero A.mulVecLin).2 fun v hv ↦ h ?_
  simp only [← mulVec_mulVec]
  exact (congrArg (Aᴴ *ᵥ ·) hv).trans (by simp)

/-- **Gram matrix and range.** In every reduced QR factorization `Rᴴ R = Aᴴ A`. At full column
rank, `R` is nonsingular and the columns of `Q` span the range of `A`. -/
theorem IsReducedQR.gram_and_range {A Q : Matrix m (Fin n) 𝕜} {R : Matrix (Fin n) (Fin n) 𝕜}
    (h : IsReducedQR A Q R) :
    Rᴴ * R = Aᴴ * A ∧
      (A.rank = n → R.det ≠ 0 ∧
        LinearMap.range (toEuclideanLin Q) = LinearMap.range (toEuclideanLin A)) := by
  obtain ⟨hQ, -, rfl⟩ := h
  have hgram : Rᴴ * R = (Q * R)ᴴ * (Q * R) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul]
  refine ⟨hgram, fun hA ↦ ?_⟩
  have hdet : R.det ≠ 0 := by
    have h := (isUnit_iff_isUnit_det _).1 (isUnit_conjTranspose_mul_self_of_rank_eq _ hA)
    rw [← hgram, det_mul] at h
    exact right_ne_zero_of_mul h.ne_zero
  refine ⟨hdet, le_antisymm ?_ ?_⟩
  · have hQ' : Q = Q * R * R⁻¹ := by
      rw [Matrix.mul_assoc, mul_nonsing_inv R (isUnit_iff_ne_zero.2 hdet), Matrix.mul_one]
    conv_lhs => rw [hQ']
    rw [toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _
  · rw [toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _

/-- Two reduced QR factorizations of the same matrix whose triangular factors have positive
diagonals coincide. -/
theorem IsReducedQR.eq_of_pos {A Q Q' : Matrix m (Fin n) 𝕜} {R R' : Matrix (Fin n) (Fin n) 𝕜}
    (h : IsReducedQR A Q R) (h' : IsReducedQR A Q' R') (hp : ∀ i, 0 < R i i)
    (hp' : ∀ i, 0 < R' i i) : Q' = Q ∧ R' = R := by
  have hd : IsUnit R.det := by
    rw [det_of_isUpperTriangular h.2.1, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (hp i).ne'
  -- The change of factor `W = R' R⁻¹` is unitary and upper triangular with positive diagonal.
  set W := R' * R⁻¹ with hW
  have hWq : Q' * W = Q := by
    rw [hW, ← Matrix.mul_assoc, ← h'.2.2, h.2.2, Matrix.mul_assoc, mul_nonsing_inv _ hd,
      Matrix.mul_one]
  have hWu : W ∈ unitaryGroup (Fin n) 𝕜 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← h.1, ← hWq, conjTranspose_mul Q' W,
      Matrix.mul_assoc Wᴴ, ← Matrix.mul_assoc Q'ᴴ, h'.1, Matrix.one_mul]
  let := invertibleOfIsUnitDet R hd
  have hir : R⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular h.2.1
  have hwp (i : Fin n) : 0 < W i i := by
    rw [hW, mul_apply_diag_of_isUpperTriangular h'.2.1 hir,
      eq_inv_of_mul_eq_one_left (inv_apply_diag_mul_of_isUpperTriangular h.2.1 i)]
    exact mul_pos (hp' i) (RCLike.inv_pos_of_pos (hp i))
  have hw : W = 1 := IsUpperTriangular.eq_one_of_mem_unitaryGroup (h'.2.1.mul hir) hWu hwp
  refine ⟨by rw [← hWq, hw, Matrix.mul_one], ?_⟩
  rw [← Matrix.mul_one R', ← nonsing_inv_mul _ hd, ← Matrix.mul_assoc, ← hW, hw, Matrix.one_mul]

/-- **Uniqueness of the reduced QR factorization.** At full column rank the reduced QR
factorization with positive real diagonal of `R` exists and is unique. -/
theorem existsUnique_isReducedQR (A : Matrix m (Fin n) 𝕜) (hA : A.rank = n) :
    ∃! QR : Matrix m (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜,
      IsReducedQR A QR.1 QR.2 ∧ ∀ i, 0 < RCLike.re (QR.2 i i) ∧ RCLike.im (QR.2 i i) = 0 := by
  simp only [← RCLike.pos_iff]
  -- `R` is the Cholesky factor of `Aᴴ A`, and `Q = A R⁻¹`.
  obtain ⟨R, hRt, hRp, hR⟩ := (PosDef.conjTranspose_mul_self A
    (mulVec_injective_of_rank_eq A hA)).exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hd : IsUnit R.det := by
    rw [det_of_isUpperTriangular hRt, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (hRp i).ne'
  have hQ : (A * R⁻¹)ᴴ * (A * R⁻¹) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ← hR, Matrix.mul_assoc,
      mul_nonsing_inv _ hd, Matrix.mul_one, ← conjTranspose_mul,
      mul_nonsing_inv _ hd, conjTranspose_one]
  have hQR : A = A * R⁻¹ * R := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]
  have hex : IsReducedQR A (A * R⁻¹) R := ⟨hQ, hRt, hQR⟩
  refine ⟨(A * R⁻¹, R), ⟨hex, hRp⟩, fun ⟨Q', R'⟩ ⟨h', hp'⟩ ↦ ?_⟩
  obtain ⟨hq, hr⟩ := hex.eq_of_pos h' hRp hp'
  exact Prod.ext hq hr

end Reduced

/-- **The real case and the Cholesky factor.** For a real `m × n` matrix `A` of rank `n`
(equivalently, with `Aᵀ A` positive definite), the factor `R` with positive diagonal of a reduced
QR factorization is the transpose of the Cholesky factor of `Aᵀ A`. -/
theorem IsReducedQR.transpose_eq_cholesky {m : Type*} [Fintype m] {n : ℕ}
    {A Q : Matrix m (Fin n) ℝ} {R : Matrix (Fin n) (Fin n) ℝ} (h : IsReducedQR A Q R)
    (hp : ∀ i, 0 < R i i) (hA : (Aᵀ * A).PosDef) :
    Rᵀ = (TauCeti.cholesky ⟨⟨Aᵀ * A, hA.isHermitian.isSelfAdjoint⟩, hA⟩).val := by
  have hL := TauCeti.eq_cholesky_of_mul_transpose_self_eq
    ⟨⟨Aᵀ * A, hA.isHermitian.isSelfAdjoint⟩, hA⟩ ⟨Rᵀ, h.2.1.transpose, hp⟩ (by
      simpa only [transpose_transpose, conjTranspose_eq_transpose_of_trivial] using
        h.gram_and_range.1)
  exact congrArg Subtype.val hL

end Matrix
