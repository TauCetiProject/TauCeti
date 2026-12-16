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
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Cholesky.Equiv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Unitary.Basic
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The QR factorization

Every `m × n` matrix `A` over `𝕜 = ℝ` or `ℂ` is `Q R` with `Q` unitary and `R` upper trapezoidal
(`R i j = 0` for `j < i`). For `n ≤ m`, keeping the first `n` columns of `Q` and the first `n`
rows of `R` gives a *reduced* QR factorization `A = Q R` with `Qᴴ Q = 1` and `R` upper
triangular of order `n`.

In every reduced QR factorization `Rᴴ R = Aᴴ A`. At full column rank `R` is nonsingular and
the columns of `Q` span the range of `A`. With positive real diagonal, `R` is a Cholesky factor
of the positive definite matrix `Aᴴ A`, and the reduced QR factorization is unique. For real
`A` of full column rank, `R` with positive diagonal is the transpose of the Cholesky factor
`TauCeti.cholesky` of `Aᵀ A`.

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
* `TauCeti.diagonal_diag_eq_and_norm_eq_one_of_mem_unitary_of_isUpperTriangular`: a unitary upper
  triangular matrix is diagonal with diagonal entries of norm `1`.
* `TauCeti.exists_phase_of_mul_eq_mul`: two QR factorizations `Q₁ R₁ = Q₂ R₂` of a nonsingular
  square matrix, with `Q₁`, `Q₂` unitary, differ by a phase matrix: `Q₂ = Q₁ S` and `R₂ = Sᴴ R₁`
  with `S = diagonal s`, `‖s i‖ = 1`.
* `TauCeti.eq_and_eq_of_mul_eq_mul_of_pos`: such factorizations with positive real diagonals of
  `R₁`, `R₂` coincide.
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
  let R := A.toEuclideanLin.toMatrix g.toBasis q.toBasis
  refine ⟨e.toBasis.toMatrix q.toBasis, e.toMatrix_orthonormalBasis_mem_unitary q, R,
    fun i j hij ↦ ?_, ?_⟩
  · have hf : f ⟨j.val, hij.trans i.isLt⟩ = A.toEuclideanLin (g j) := dite_eq_left j.isLt
    have hR : R i j = q.repr (A.toEuclideanLin (g j)) i := by
      simp only [R, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.coe_toBasis]
    rw [hR, ← hf]
    exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular' hd f
      (Fin.mk_lt_mk.mpr hij)
  · dsimp only [R]
    rw [basis_toMatrix_mul_linearMap_toMatrix,
      toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

/-- A *reduced QR factorization* `A = Q R` of an `m × n` matrix: `Q` (of size `m × n`) has
orthonormal columns and `R` (of order `n`) is upper triangular. -/
def IsReducedQR {m : Type*} [Fintype m] {n : ℕ} (A Q : Matrix m (Fin n) 𝕜)
    (R : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  Qᴴ * Q = 1 ∧ R.IsUpperTriangular ∧ A = Q * R

section ReducedAPI

variable {m : Type*} [Fintype m] {n : ℕ}
variable {A Q : Matrix m (Fin n) 𝕜} {R : Matrix (Fin n) (Fin n) 𝕜}

/-- A reduced QR factorization consists of orthonormal columns, an upper triangular factor,
and the factorization identity. -/
theorem isReducedQR_iff :
    IsReducedQR A Q R ↔ Qᴴ * Q = 1 ∧ R.IsUpperTriangular ∧ A = Q * R := (Iff.rfl)

/-- Construct a reduced QR factorization from its three defining properties. -/
theorem IsReducedQR.mk' (hQ : Qᴴ * Q = 1) (hR : R.IsUpperTriangular) (hA : A = Q * R) :
    IsReducedQR A Q R :=
  isReducedQR_iff.mpr ⟨hQ, hR, hA⟩

/-- The columns of the orthogonal factor in a reduced QR factorization are orthonormal. -/
theorem IsReducedQR.conjTranspose_mul_self_eq_one (h : IsReducedQR A Q R) : Qᴴ * Q = 1 :=
  (isReducedQR_iff.mp h).1

/-- The square factor in a reduced QR factorization is upper triangular. -/
theorem IsReducedQR.isUpperTriangular (h : IsReducedQR A Q R) : R.IsUpperTriangular :=
  (isReducedQR_iff.mp h).2.1

/-- A reduced QR factorization reconstructs the original matrix. -/
theorem IsReducedQR.eq_mul (h : IsReducedQR A Q R) : A = Q * R :=
  (isReducedQR_iff.mp h).2.2

end ReducedAPI

/-- **Reduced QR factorization.** For `n ≤ m` every `m × n` matrix has a reduced QR
factorization: the first `n` columns of `Q` and rows of `R` in a full QR factorization. -/
theorem exists_isReducedQR {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (hnm : n ≤ m) :
    ∃ Q R, IsReducedQR A Q R := by
  obtain ⟨Q, hQ, R, hR, rfl⟩ := exists_unitary_mul_upperTrapezoidal A
  let c : Fin n → Fin m := Fin.castLE hnm
  refine ⟨Q.submatrix id c, R.submatrix c id,
    IsReducedQR.mk' ?_ (fun i j hij ↦ hR (c i) j hij) ?_⟩
  · have hQQ : Qᴴ * Q = 1 := Unitary.star_mul_self_of_mem hQ
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id, hQQ,
      submatrix_one _ (Fin.castLE_injective hnm)]
  · simpa only [submatrix_id_id] using
      submatrix_mul_of_injective_right Q R id c id (Fin.castLE_injective hnm) (fun k j hkj ↦ by
        have hk : k.val < n := by
          by_contra hk
          exact hkj (hR k j (j.isLt.trans_le (Nat.le_of_not_gt hk)))
        exact ⟨⟨k.val, hk⟩, rfl⟩)

section Reduced

variable {m : Type*} [Fintype m] {n : ℕ}

/-- The triangular factor in a reduced QR factorization has the same Gram matrix as `A`. -/
theorem IsReducedQR.conjTranspose_mul_self {A Q : Matrix m (Fin n) 𝕜}
    {R : Matrix (Fin n) (Fin n) 𝕜} (h : IsReducedQR A Q R) : Rᴴ * R = Aᴴ * A := by
  rw [h.eq_mul, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ,
    h.conjTranspose_mul_self_eq_one, Matrix.one_mul]

/-- At full column rank, the triangular factor in a reduced QR factorization is nonsingular. -/
theorem IsReducedQR.det_ne_zero {A Q : Matrix m (Fin n) 𝕜}
    {R : Matrix (Fin n) (Fin n) 𝕜} (h : IsReducedQR A Q R) (hA : A.rank = n) : R.det ≠ 0 := by
  have hinj := (rank_eq_card_iff_mulVec_injective A).mp (hA.trans (Fintype.card_fin n).symm)
  have hd := (isUnit_iff_isUnit_det _).mp (PosDef.conjTranspose_mul_self A hinj).isUnit
  rw [← h.conjTranspose_mul_self, det_mul] at hd
  exact right_ne_zero_of_mul hd.ne_zero

/-- At full column rank, the orthogonal factor and the original matrix have the same range. -/
theorem IsReducedQR.range_toEuclideanLin_eq {A Q : Matrix m (Fin n) 𝕜}
    {R : Matrix (Fin n) (Fin n) 𝕜} (h : IsReducedQR A Q R) (hA : A.rank = n) :
    LinearMap.range (toEuclideanLin Q) = LinearMap.range (toEuclideanLin A) := by
  have hd := isUnit_iff_ne_zero.mpr (h.det_ne_zero hA)
  apply le_antisymm
  · have hQ : Q = A * R⁻¹ := by
      rw [h.eq_mul, Matrix.mul_assoc, mul_nonsing_inv R hd, Matrix.mul_one]
    rw [hQ, toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _
  · rw [h.eq_mul, toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _

/-- **Gram matrix and range.** In every reduced QR factorization `Rᴴ R = Aᴴ A`. At full column
rank, `R` is nonsingular and the columns of `Q` span the range of `A`. -/
theorem IsReducedQR.gram_and_range {A Q : Matrix m (Fin n) 𝕜} {R : Matrix (Fin n) (Fin n) 𝕜}
    (h : IsReducedQR A Q R) :
    Rᴴ * R = Aᴴ * A ∧
      (A.rank = n → R.det ≠ 0 ∧
        LinearMap.range (toEuclideanLin Q) = LinearMap.range (toEuclideanLin A)) :=
  ⟨h.conjTranspose_mul_self, fun hA ↦ ⟨h.det_ne_zero hA, h.range_toEuclideanLin_eq hA⟩⟩

/-- Two reduced QR factorizations of the same matrix whose triangular factors have positive
diagonals coincide. -/
theorem IsReducedQR.eq_of_pos {A Q Q' : Matrix m (Fin n) 𝕜} {R R' : Matrix (Fin n) (Fin n) 𝕜}
    (h : IsReducedQR A Q R) (h' : IsReducedQR A Q' R') (hp : ∀ i, 0 < R i i)
    (hp' : ∀ i, 0 < R' i i) : Q' = Q ∧ R' = R := by
  have hd : IsUnit R.det :=
    isUnit_iff_ne_zero.mpr (h.isUpperTriangular.det_ne_zero_iff.mpr fun i ↦ (hp i).ne')
  -- The change of factor `W = R' R⁻¹` is unitary and upper triangular with positive diagonal.
  set W := R' * R⁻¹ with hW
  have hWq : Q' * W = Q := by
    calc
      Q' * W = A * R⁻¹ := by rw [hW, ← Matrix.mul_assoc, ← h'.eq_mul]
      _ = Q := by rw [h.eq_mul]; simp [Matrix.mul_assoc, mul_nonsing_inv _ hd]
  have hWu : W ∈ unitaryGroup (Fin n) 𝕜 := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    have hgram := h.conjTranspose_mul_self_eq_one
    rw [← hWq] at hgram
    simpa [conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q'ᴴ, h'.conjTranspose_mul_self_eq_one] using hgram
  let := invertibleOfIsUnitDet R hd
  have hir : R⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular h.isUpperTriangular
  have hwp (i : Fin n) : 0 < W i i := by
    rw [hW, mul_apply_diag_of_isUpperTriangular h'.isUpperTriangular hir,
      eq_inv_of_mul_eq_one_left (inv_apply_diag_mul_of_isUpperTriangular h.isUpperTriangular i)]
    exact mul_pos (hp' i) (RCLike.inv_pos_of_pos (hp i))
  have hw : W = 1 :=
    IsUpperTriangular.eq_one_of_mem_unitaryGroup (h'.isUpperTriangular.mul hir) hWu hwp
  refine ⟨by rw [← hWq, hw, Matrix.mul_one], ?_⟩
  have hWR : W * R = R' := by simp [hW, Matrix.mul_assoc, nonsing_inv_mul _ hd]
  simpa only [hw, Matrix.one_mul] using hWR.symm

/-- **Uniqueness of the reduced QR factorization.** At full column rank the reduced QR
factorization with positive real diagonal of `R` exists and is unique. -/
theorem existsUnique_isReducedQR (A : Matrix m (Fin n) 𝕜) (hA : A.rank = n) :
    ∃! QR : Matrix m (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜,
      IsReducedQR A QR.1 QR.2 ∧ ∀ i, 0 < RCLike.re (QR.2 i i) ∧ RCLike.im (QR.2 i i) = 0 := by
  simp only [← RCLike.pos_iff]
  -- `R` is the Cholesky factor of `Aᴴ A`, and `Q = A R⁻¹`.
  have hinj := (rank_eq_card_iff_mulVec_injective A).mp (hA.trans (Fintype.card_fin n).symm)
  obtain ⟨R, hRt, hRp, hR⟩ :=
    (PosDef.conjTranspose_mul_self A hinj).exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hd : IsUnit R.det :=
    isUnit_iff_ne_zero.mpr (hRt.det_ne_zero_iff.mpr fun i ↦ (hRp i).ne')
  have hQ : (A * R⁻¹)ᴴ * (A * R⁻¹) = 1 := by
    calc
      (A * R⁻¹)ᴴ * (A * R⁻¹) = R⁻¹ᴴ * (Aᴴ * A) * R⁻¹ := by
        simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = (R * R⁻¹)ᴴ * (R * R⁻¹) := by
        rw [← hR]
        simp [conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp [mul_nonsing_inv _ hd]
  have hQR : A = A * R⁻¹ * R := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hd, Matrix.mul_one]
  have hex : IsReducedQR A (A * R⁻¹) R := .mk' hQ hRt hQR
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
    ⟨⟨Aᵀ * A, hA.isHermitian.isSelfAdjoint⟩, hA⟩ ⟨Rᵀ, h.isUpperTriangular.transpose, hp⟩ (by
      simpa only [transpose_transpose, conjTranspose_eq_transpose_of_trivial] using
        h.conjTranspose_mul_self)
  exact congrArg Subtype.val hL

end Matrix

/-! ### Phases of square QR factorizations -/

open Matrix

namespace TauCeti

section Phase

/-- A unitary upper triangular matrix over a nontrivial commutative normed ring with a `C⋆` star
structure (such as `ℝ` or `ℂ`) is a phase matrix: it is the diagonal matrix of its diagonal
entries, and these have norm `1`. -/
theorem diagonal_diag_eq_and_norm_eq_one_of_mem_unitary_of_isUpperTriangular {𝕜 : Type*}
    [NormedCommRing 𝕜] [StarRing 𝕜] [CStarRing 𝕜] [Nontrivial 𝕜] {n : Type*} [Fintype n]
    [LinearOrder n] {W : Matrix n n 𝕜} (hWu : W ∈ unitary (Matrix n n 𝕜))
    (hWt : W.IsUpperTriangular) :
    diagonal W.diag = W ∧ ∀ i, ‖W.diag i‖ = 1 := by
  have hWd : diagonal W.diag = W := by
    refine ((mem_comap_toUnits_upperTriangularGroup_iff (U := ⟨W, hWu⟩)).1 ?_).diagonal_diag
    rw [Subgroup.mem_comap, UpperTriangularGroup.mem_iff, Unitary.val_toUnits_apply]
    exact hWt
  refine ⟨hWd, fun i ↦ ?_⟩
  rw [← hWd, diagonal_mem_unitary, Pi.mem_unitary_iff] at hWu
  exact CStarRing.norm_of_mem_unitary (hWu i)

variable {𝕜 : Type*} [NormedField 𝕜] [StarRing 𝕜] [CStarRing 𝕜] {n : Type*} [Fintype n]
  [LinearOrder n]

/-- **QR factorizations are unique up to phases.** Two QR factorizations `M = Q₁ R₁ = Q₂ R₂` of a
nonsingular square matrix over a normed field with a `C⋆` star structure (such as `ℝ` or `ℂ`),
with `Q₁`, `Q₂` unitary and `R₁`, `R₂` upper triangular, differ by a phase matrix
`S = diagonal s` with `‖s i‖ = 1` for every `i`: `Q₂ = Q₁ S` and `R₂ = Sᴴ R₁`. -/
theorem exists_phase_of_mul_eq_mul {M Q₁ Q₂ R₁ R₂ : Matrix n n 𝕜} (hM : M.det ≠ 0)
    (hQ₁ : Q₁ ∈ unitary (Matrix n n 𝕜)) (hQ₂ : Q₂ ∈ unitary (Matrix n n 𝕜))
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular) (h₁ : M = Q₁ * R₁)
    (h₂ : M = Q₂ * R₂) :
    ∃ s : n → 𝕜, (∀ i, ‖s i‖ = 1) ∧ Q₂ = Q₁ * diagonal s ∧ R₂ = (diagonal s)ᴴ * R₁ := by
  -- cancellation of a unitary factor on the left, in both orders
  have cancel {Q : Matrix n n 𝕜} (hQ : Q ∈ unitary (Matrix n n 𝕜)) (X : Matrix n n 𝕜) :
      Qᴴ * (Q * X) = X ∧ Q * (Qᴴ * X) = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hQ, Unitary.mul_star_self_of_mem hQ, Matrix.one_mul]
    exact ⟨rfl, rfl⟩
  have h₁' : Q₁ᴴ * M = R₁ := by rw [h₁, (cancel hQ₁ _).1]
  have h₂' : Q₂ᴴ * M = R₂ := by rw [h₂, (cancel hQ₂ _).1]
  have hd : IsUnit R₂.det := by
    rw [h₂, det_mul] at hM
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hM)
  let _ := invertibleOfIsUnitDet R₂ hd
  -- `W = Q₁ᴴ Q₂ = R₁ R₂⁻¹` is unitary and upper triangular, hence a diagonal matrix
  set W := Q₁ᴴ * Q₂ with hW
  have hWu : W ∈ unitary (Matrix n n 𝕜) := mul_mem (Unitary.star_mem hQ₁) hQ₂
  have hWt : W.IsUpperTriangular := by
    have hQ : Q₂ = M * R₂⁻¹ := by rw [h₂, Matrix.mul_assoc, mul_nonsing_inv _ hd, Matrix.mul_one]
    rw [hW, hQ, ← Matrix.mul_assoc, h₁']
    exact hR₁.mul (blockTriangular_inv_of_blockTriangular hR₂)
  obtain ⟨hWd, hWn⟩ := diagonal_diag_eq_and_norm_eq_one_of_mem_unitary_of_isUpperTriangular hWu hWt
  refine ⟨W.diag, hWn, ?_, ?_⟩
  · rw [hWd, hW, (cancel hQ₁ _).2]
  · rw [hWd, hW, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← h₁',
      (cancel hQ₁ _).2, h₂']

end Phase

variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]

/-- **Uniqueness of square QR factorizations with positive diagonal.** Two QR factorizations
`Q₁ R₁ = Q₂ R₂` of the same square matrix, with unitary `Q₁`, `Q₂` and upper triangular `R₁`,
`R₂` with positive real diagonals, coincide. -/
theorem eq_and_eq_of_mul_eq_mul_of_pos {Q₁ Q₂ R₁ R₂ : Matrix n n 𝕜}
    (hQ₁ : Q₁ ∈ unitary (Matrix n n 𝕜)) (hQ₂ : Q₂ ∈ unitary (Matrix n n 𝕜))
    (hR₁ : R₁.IsUpperTriangular) (hR₂ : R₂.IsUpperTriangular)
    (hp₁ : ∀ i, 0 < RCLike.re (R₁ i i) ∧ RCLike.im (R₁ i i) = 0)
    (hp₂ : ∀ i, 0 < RCLike.re (R₂ i i) ∧ RCLike.im (R₂ i i) = 0) (h : Q₁ * R₁ = Q₂ * R₂) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have hpos₁ (i : n) : 0 < R₁ i i := RCLike.pos_iff.mpr (hp₁ i)
  have hpos₂ (i : n) : 0 < R₂ i i := RCLike.pos_iff.mpr (hp₂ i)
  have hdet : (Q₁ * R₁).det ≠ 0 := by
    have hQ : IsUnit Q₁ := (Unitary.toUnits ⟨Q₁, hQ₁⟩).isUnit
    rw [det_mul, det_of_isUpperTriangular hR₁]
    exact mul_ne_zero ((isUnit_iff_isUnit_det Q₁).mp hQ).ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hpos₁ i).ne')
  obtain ⟨s, hs, hQ, hR⟩ := exists_phase_of_mul_eq_mul hdet hQ₁ hQ₂ hR₁ hR₂ rfl h
  -- each phase `star (s i) = R₂ i i / R₁ i i` is positive of norm `1`, hence `1`
  have hs1 : s = fun _ ↦ 1 := by
    funext i
    have hi : R₂ i i = star (s i) * R₁ i i := by
      rw [hR, diagonal_conjTranspose, diagonal_mul, Pi.star_apply]
    have hpos : 0 < star (s i) := by
      simpa [hi, (hpos₁ i).ne'] using div_pos (hpos₂ i) (hpos₁ i)
    have h1 : star (s i) = 1 := by
      rw [← RCLike.norm_of_nonneg' hpos.le, norm_star, hs, RCLike.ofReal_one]
    simpa using congrArg star h1
  rw [hs1, diagonal_one, Matrix.mul_one] at hQ
  rw [hs1, diagonal_one, conjTranspose_one, Matrix.one_mul] at hR
  exact ⟨hQ.symm, hR.symm⟩

end TauCeti
