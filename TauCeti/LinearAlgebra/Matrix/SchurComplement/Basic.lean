/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Schur complements and rank-one inverse updates

Generalized Schur complements of positive-semidefinite block matrices are positive
semidefinite. The inverse used in the complement need only be Hermitian and satisfy
`P * D * P = P`; in particular the result applies to a singular block's pseudoinverse.

For a square matrix `A` and an index `i`, write `B` for the principal submatrix of `A` on the
indices other than `i`. When `B` is invertible, the reciprocal of the diagonal entry `(A⁻¹) i i`
is the scalar Schur complement `A i i - aᵢ ⬝ᵥ B⁻¹ *ᵥ aⁱ` of `B` in `A`, where `aᵢ` and `aⁱ` are
the `i`-th row and column of `A` with the entry `A i i` removed. This holds also when `A` is
singular, both sides then being zero, and when `i` is the only index, `B` then being empty.

For an invertible matrix `A`, the Sherman–Morrison formula expresses the inverse of
`A + vecMulVec u v` in terms of `A⁻¹`. The scalar `1 + v ⬝ᵥ (A⁻¹ *ᵥ u)` is a unit exactly
when the perturbed matrix is invertible. These results specialize Mathlib's
`Matrix.det_add_replicateCol_mul_replicateRow` and `Matrix.add_mul_mul_inv_eq_sub` to a single
column and row, over any commutative ring; the scalar inverse is `Ring.inverse`.

Mathlib's block-inverse formula `Matrix.invOf_fromBlocks₂₂_eq` is restated with `⁻¹` under
`IsUnit` hypotheses. For a block matrix `S` on `m ⊕ n` with `S` and its bottom-right block
invertible, it reads off the first block row of `S⁻¹`: the inverse of its
top-left block is the Schur complement `S₁₁ - S₁₂ S₂₂⁻¹ S₂₁`, and the regression coefficient
`S₁₂ S₂₂⁻¹` is `-(P₁₁⁻¹ P₁₂)` for the blocks of `P = S⁻¹`. When instead `S` and its top-left
block are invertible, the first block row of `S (S⁻¹ b) = b` expresses the first block of
`S⁻¹ b` through `S₁₁⁻¹`. The diagonal blocks of a positive-definite matrix, being positive
definite, are invertible. The mirror formula `Matrix.invOf_fromBlocks₁₁_eq`, for an invertible
top-left block, is restated in the same way.

For a square matrix `M` on `m ⊕ n`, `Matrix.schurCompl M` is the Schur complement
`M₂₂ - M₂₁ M₁₁⁻¹ M₁₂` of the leading block `M₁₁`, with Mathlib's matrix inverse. When `det M₁₁` is
not a unit, this inverse is `0` and the value is the trailing block `M₂₂`.

Mathlib's `Matrix.det_one_sub_mul_comm` says that `A * B` and `B * A` have the same
`det (1 - ·)`. The same holds for every positive power, because
`(A * B) ^ (k + 1) = A * ((B * A) ^ k * B)` while `(B * A) ^ k * B * A = (B * A) ^ (k + 1)`.

## Main definitions

* `Matrix.schurCompl`: the Schur complement of the leading block of a matrix on `m ⊕ n`.

## Main results

* `Matrix.schurCompl_def` and `Matrix.schurCompl_fromBlocks`: the unfolding lemmas of
  `Matrix.schurCompl`.
* `Matrix.det_eq_det_toBlocks₁₁_mul_det_schurCompl`: if `det M₁₁` is a unit, then
  `det M = det M₁₁ * det (schurCompl M)`.
* `Matrix.conjTranspose_mul_fromBlocks_one₂₂_mul`: split an orthonormal block off a
  hermitian matrix by a congruence leaving its Schur complement.
* `Matrix.IsHermitian.isHermitian_toBlocks₁₁_sub_mul_conjTranspose`,
  `Matrix.IsHermitian.det_toBlocks₁₁_sub_mul_conjTranspose` and
  `Matrix.IsHermitian.exists_isUnit_and_conjTranspose_mul_mul_eq_diagonal_sumElim`: for a
  hermitian matrix with lower right block `1`, the Schur complement is hermitian with the same
  determinant, and a diagonalization of it extends to one of the matrix.
* `IsHermitian.exists_isHermitian_det_eq_and_conjTranspose_mul_mul_eq_diagonal_of_apply_self_eq_one`
  (the block step of Gram–Schmidt): if a basis vector has norm `1` for a hermitian `b`, then a
  diagonalization of a hermitian matrix on its complement with the same determinant extends to a
  diagonalization of `b`.

* `Matrix.PosSemidef.schur_complement₂₂` and `Matrix.PosSemidef.schur_complement₁₁`:
  positivity of generalized Schur complements, without invertibility of the pivot block.
* `Matrix.PosSemidef.inv_sub_mul_inv_conjTranspose_mul_mul_mul_conjTranspose`:
  the inverse of an invertible positive semidefinite matrix dominates the prolongated inverse
  of its compression.
* `Matrix.inv_inv_apply_self_eq_sub`: the reciprocal of `(A⁻¹) i i` is the scalar Schur
  complement of the complementary principal block, whenever that block is invertible.
* `Matrix.PosDef.inv_inv_apply_self_eq_sub`: the same identity for positive-definite matrices,
  whose principal blocks are always invertible.
* `Matrix.isUnit_det_schur_of_fromBlocks₂₂` and `Matrix.inv_fromBlocks₂₂_eq`: the Schur
  complement `A - B D⁻¹ C` is invertible, and the block-inverse formula through it.
* `Matrix.inv_fromBlocks₁₁_eq`: the block-inverse formula through the Schur complement
  `D - C A⁻¹ B`.
* `Matrix.inv_toBlocks₁₁_nonsing_inv` and `Matrix.toBlocks₁₂_mul_inv_toBlocks₂₂`: the Schur
  complement and the regression coefficient of `S` from the blocks of `S⁻¹`.
* `Matrix.inv_mulVec_comp_inl_sub`: for `v = S⁻¹ b`, solving the first block row of `S v = b`
  for `v₁` with `v₂` replaced by `y`.
* `Matrix.PosDef.isUnit_det_toBlocks₁₁` and `Matrix.PosDef.isUnit_det_toBlocks₂₂`: the diagonal
  blocks of a positive-definite matrix are invertible.
* `Matrix.isUnit_add_vecMulVec_iff`: a rank-one update is invertible exactly when its
  Sherman–Morrison denominator is a unit.
* `Matrix.inv_add_vecMulVec`: the Sherman–Morrison inverse formula over a commutative ring.
* `Matrix.add_vecMulVec_mulVec_inv_mulVec` and `Matrix.inv_add_vecMulVec_mulVec`: the update
  `A + u vᵀ` sends `A⁻¹ u` to `(1 + vᵀ A⁻¹ u) u`, so its inverse sends `u` to
  `A⁻¹ u / (1 + vᵀ A⁻¹ u)` over a commutative ring, with `Ring.inverse` as the division;
  `Matrix.inv_add_smul_vecMulVec_mulVec` is the same for the weighted update `A + t u vᵀ`.
* `Matrix.trace_inv_add_vecMulVec` and `Matrix.trace_inv_sub_smul_vecMulVec`: its trace form
  over a field, `tr (A + u vᵀ)⁻¹ = tr A⁻¹ - vᵀ A⁻² u / (1 + vᵀ A⁻¹ u)`, and the same for the
  downdate `A - t v vᵀ`.
* `Matrix.det_one_sub_mul_pow_comm`: `det (1 - (A * B) ^ k) = det (1 - (B * A) ^ k)` for `k ≠ 0`.

## References

* R. A. Horn, C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  §0.7.4 (the Sherman–Morrison–Woodbury formula).
* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Springer,
  2016, Lemma 11.53, p. 308 (the inverse defect in the Galerkin setting).
-/

public section

namespace Matrix

/-- **A block-diagonal congruence identity.** For a block matrix `fromBlocks A B Bᴴ 1`, whose last
block of basis vectors is orthonormal, the multiplier `fromBlocks kS 0 (-(Bᴴ * kS)) 1`
makes the two blocks orthogonal, and transforms the first block into the congruence of the Schur
complement `A - B * Bᴴ` by `kS`. This is a change of basis when `kS` is invertible. -/
theorem conjTranspose_mul_fromBlocks_one₂₂_mul {α m p : Type*} [Ring α] [StarRing α]
    [Fintype m] [Fintype p] [DecidableEq p] (A : Matrix m m α) (B : Matrix m p α)
    (kS : Matrix m m α) :
    (fromBlocks kS 0 (-(Bᴴ * kS)) (1 : Matrix p p α))ᴴ * fromBlocks A B Bᴴ (1 : Matrix p p α) *
        fromBlocks kS 0 (-(Bᴴ * kS)) (1 : Matrix p p α) =
      fromBlocks (kSᴴ * (A - B * Bᴴ) * kS) 0 0 (1 : Matrix p p α) := by
  simp [fromBlocks_conjTranspose, fromBlocks_multiply, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- **The Schur complement of a hermitian block matrix is hermitian.** For a hermitian `c` on
`m ⊕ o`, the matrix `c.toBlocks₁₁ - c.toBlocks₁₂ * c.toBlocks₁₂ᴴ` is hermitian. When
`c.toBlocks₂₂ = 1`, this is the Schur complement of the second block. -/
theorem IsHermitian.isHermitian_toBlocks₁₁_sub_mul_conjTranspose {α m o : Type*} [Ring α]
    [StarRing α] [Fintype o] {c : Matrix (m ⊕ o) (m ⊕ o) α} (hc : c.IsHermitian) :
    (c.toBlocks₁₁ - c.toBlocks₁₂ * c.toBlocks₁₂ᴴ).IsHermitian := by
  rw [toBlocks₁₁_eq_submatrix]
  exact (hc.submatrix Sum.inl).sub (isHermitian_mul_conjTranspose_self _)

/-- **The Schur complement of a hermitian block matrix has the same determinant.** For a
hermitian `c` on `m ⊕ o` with `c.toBlocks₂₂ = 1`, the Schur complement
`c.toBlocks₁₁ - c.toBlocks₁₂ * c.toBlocks₁₂ᴴ` has the determinant of `c`. -/
theorem IsHermitian.det_toBlocks₁₁_sub_mul_conjTranspose {α m o : Type*} [CommRing α]
    [Star α] [Fintype m] [DecidableEq m] [Fintype o] [DecidableEq o]
    {c : Matrix (m ⊕ o) (m ⊕ o) α} (hc : c.IsHermitian) (h22 : c.toBlocks₂₂ = 1) :
    (c.toBlocks₁₁ - c.toBlocks₁₂ * c.toBlocks₁₂ᴴ).det = c.det := by
  rw [← det_fromBlocks_one₂₂, ← h22, hc.fromBlocks_toBlocks]

/-- **A diagonalization of the Schur complement extends to the block matrix.** For a hermitian
`c` on `m ⊕ o` with `c.toBlocks₂₂ = 1`, every invertible `kS` that makes the Schur complement
`c.toBlocks₁₁ - c.toBlocks₁₂ * c.toBlocks₁₂ᴴ` diagonal extends to an invertible `K` that makes
`c` diagonal, with the entries `1` on the second block. -/
theorem IsHermitian.exists_isUnit_and_conjTranspose_mul_mul_eq_diagonal_sumElim
    {α m o : Type*} [CommRing α] [StarRing α] [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] {c : Matrix (m ⊕ o) (m ⊕ o) α} (hc : c.IsHermitian) (h22 : c.toBlocks₂₂ = 1)
    {kS : Matrix m m α} (hkS : IsUnit kS) {d : m → α}
    (hd : kSᴴ * (c.toBlocks₁₁ - c.toBlocks₁₂ * c.toBlocks₁₂ᴴ) * kS = diagonal d) :
    ∃ K : Matrix (m ⊕ o) (m ⊕ o) α, IsUnit K ∧ Kᴴ * c * K = diagonal (Sum.elim d 1) := by
  refine ⟨Matrix.fromBlocks kS 0 (-(c.toBlocks₁₂ᴴ * kS)) 1, ?_, ?_⟩
  · exact isUnit_fromBlocks_zero₁₂.2 ⟨hkS, isUnit_one⟩
  have hcb : c = Matrix.fromBlocks c.toBlocks₁₁ c.toBlocks₁₂ c.toBlocks₁₂ᴴ 1 := by
    rw [← h22, hc.fromBlocks_toBlocks]
  have hK := conjTranspose_mul_fromBlocks_one₂₂_mul c.toBlocks₁₁ c.toBlocks₁₂ kS
  rw [hd, ← hcb] at hK
  rw [hK, ← fromBlocks_diagonal, Pi.one_def, diagonal_one]

namespace IsHermitian

/-- **The block step of Gram–Schmidt.** If the `i`-th basis vector has norm `1` for a hermitian
`b`, then `b` splits as this line plus a hermitian matrix `c` on the complement of `i` with the
same determinant: every invertible `kS` that makes `c` diagonal extends to an invertible `k` that
makes `b` diagonal, with the entry `1` at `i`. -/
theorem exists_isHermitian_det_eq_and_conjTranspose_mul_mul_eq_diagonal_of_apply_self_eq_one
    {R n : Type*} [CommRing R] [StarRing R] [Fintype n] [DecidableEq n] {b : Matrix n n R}
    (hb : b.IsHermitian) {i : n} (hi : b i i = 1) :
    ∃ c : Matrix {j // j ≠ i} {j // j ≠ i} R, c.IsHermitian ∧ c.det = b.det ∧
      ∀ kS : Matrix {j // j ≠ i} {j // j ≠ i} R, IsUnit kS → ∀ d, kSᴴ * c * kS = diagonal d →
        ∃ k : Matrix n n R, IsUnit k ∧
          kᴴ * b * k = diagonal fun j ↦ if h : j = i then 1 else d ⟨j, h⟩ := by
  -- order the basis as the complement of `i`, followed by `i`
  let e : {j // j ≠ i} ⊕ {j // j = i} ≃ n :=
    (Equiv.sumComm _ _).trans (Equiv.sumCompl (· = i))
  set c := b.submatrix e e with hc
  have h22 : c.toBlocks₂₂ = 1 := by
    ext ⟨a, rfl⟩ ⟨a', rfl⟩
    simp [c, e, toBlocks₂₂, hi]
  have hcH : c.IsHermitian := hb.submatrix e
  refine ⟨_, hcH.isHermitian_toBlocks₁₁_sub_mul_conjTranspose,
    by rw [hcH.det_toBlocks₁₁_sub_mul_conjTranspose h22, hc, det_submatrix_equiv_self],
    fun kS hkS d hd ↦ ?_⟩
  -- transport the diagonalizing basis of `c` back along `e`
  obtain ⟨K, hK, hKc⟩ :=
    hcH.exists_isUnit_and_conjTranspose_mul_mul_eq_diagonal_sumElim h22 hkS hd
  refine ⟨K.submatrix e.symm e.symm, (isUnit_submatrix_equiv _ _).2 hK, ?_⟩
  have hbc : b = c.submatrix e.symm e.symm := by
    rw [hc, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rw [conjTranspose_submatrix, hbc, submatrix_mul_equiv, submatrix_mul_equiv]
  rw [hKc, submatrix_diagonal_equiv]
  congr 1
  funext j
  by_cases h : j = i <;> simp [e, h]

end IsHermitian

section Generalized

variable {m n R : Type*} [Ring R] [PartialOrder R] [StarRing R]

/-- A generalized Schur complement of the bottom-right block of a positive-semidefinite
matrix is positive semidefinite. Only the Hermitian property and the second generalized-inverse
equation are needed, so the block may be singular. -/
theorem PosSemidef.schur_complement₂₂ [Fintype n]
    {A : Matrix m m R} {B : Matrix m n R}
    {D P : Matrix n n R} (h : (fromBlocks A B Bᴴ D).PosSemidef)
    (hP : P.IsHermitian) (hPDP : P * D * P = P) :
    (A - B * P * Bᴴ).PosSemidef := by
  classical
  refine posSemidef_iff_submatrix_finset.mpr fun s ↦ ?_
  let e : s → m := (↑)
  have hmat : (fromBlocks A B Bᴴ D).submatrix (Sum.map e id) (Sum.map e id) =
      fromBlocks (A.submatrix e e) (B.submatrix e id) (B.submatrix e id)ᴴ D := by
    ext (i | i) (j | j) <;> simp [conjTranspose_apply]
  have hsub : (A - B * P * Bᴴ).submatrix e e =
      A.submatrix e e - B.submatrix e id * P * (B.submatrix e id)ᴴ := by
    rw [submatrix_sub, Pi.sub_apply, Pi.sub_apply,
      submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_mul _ _ _ id _ Function.bijective_id, conjTranspose_submatrix]
    simp
  have hcancel : B.submatrix e id * P * D * P = B.submatrix e id * P := by
    simpa only [Matrix.mul_assoc] using congrArg (B.submatrix e id * ·) hPDP
  have hcompress :
      fromCols 1 (-(B.submatrix e id * P)) * fromBlocks (A.submatrix e e) (B.submatrix e id)
          (B.submatrix e id)ᴴ D * (fromCols 1 (-(B.submatrix e id * P)))ᴴ =
        (A - B * P * Bᴴ).submatrix e e := by
    rw [hsub]
    simp only [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_one,
      conjTranspose_neg, conjTranspose_mul, hP.eq,
      fromCols_mul_fromBlocks, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, hcancel]
    abel
  rw [← hcompress, ← hmat]
  exact (h.submatrix _).mul_mul_conjTranspose_same _

/-- A generalized Schur complement of the top-left block of a positive-semidefinite matrix
is positive semidefinite, including when that block is singular. -/
theorem PosSemidef.schur_complement₁₁ [Fintype m]
    {A P : Matrix m m R} {B : Matrix m n R} {D : Matrix n n R}
    (h : (fromBlocks A B Bᴴ D).PosSemidef)
    (hP : P.IsHermitian) (hPAP : P * A * P = P) :
    (D - Bᴴ * P * B).PosSemidef := by
  have hswap := h.submatrix (Equiv.sumComm n m)
  rw [Equiv.sumComm_apply, fromBlocks_submatrix_sum_swap_sum_swap] at hswap
  have hswap' : (fromBlocks D Bᴴ (Bᴴ)ᴴ A).PosSemidef := by
    simpa only [conjTranspose_conjTranspose] using hswap
  simpa only [conjTranspose_conjTranspose] using hswap'.schur_complement₂₂ hP hPAP

end Generalized

/-- The inverse of an invertible positive semidefinite matrix dominates the prolongation of
the inverse of its compression. This also holds for singular compressions, since the totalized
matrix inverse then vanishes. -/
theorem PosSemidef.inv_sub_mul_inv_conjTranspose_mul_mul_mul_conjTranspose {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] [PartialOrder R] [StarRing R] {A : Matrix m m R}
    (hA : A.PosSemidef) (hAu : IsUnit A) (P : Matrix m n R) :
    (A⁻¹ - P * (Pᴴ * A * P)⁻¹ * Pᴴ).PosSemidef := by
  let := hAu.invertible
  have hblock : (fromBlocks A⁻¹ P Pᴴ (Pᴴ * A * P)).PosSemidef := by
    simpa [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_mul,
      hA.isHermitian.inv.eq, mul_fromCols, fromRows_mul_fromCols, Matrix.mul_assoc] using
      hA.conjTranspose_mul_mul_same (fromCols A⁻¹ P)
  have hC := hA.conjTranspose_mul_mul_same P
  refine hblock.schur_complement₂₂ hC.inv.isHermitian ?_
  rcases nonsing_inv_cancel_or_zero (Pᴴ * A * P) with ⟨h, _⟩ | h <;> simp [h]

section RankOne

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A rank-one perturbation of an invertible matrix is invertible exactly when its
Sherman–Morrison denominator is a unit. -/
theorem isUnit_add_vecMulVec_iff (A : Matrix n n R) (hA : IsUnit A) (u v : n → R) :
    IsUnit (A + vecMulVec u v) ↔ IsUnit (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  have hd := (isUnit_iff_isUnit_det A).1 hA
  rw [isUnit_iff_isUnit_det, vecMulVec_eq Unit,
    det_add_replicateCol_mul_replicateRow hd]
  simp only [IsUnit.mul_iff, hd, true_and]
  rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol, det_unique]
  simp

/-- **Sherman–Morrison formula** over a commutative ring. The rank-one correction is the
outer product of the updated column and row, divided by the scalar denominator. -/
theorem inv_add_vecMulVec (A : Matrix n n R) (hA : IsUnit A) (u v : n → R)
    (hd : IsUnit (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))) :
    (A + vecMulVec u v)⁻¹ = A⁻¹ -
      Ring.inverse (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) • vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹) := by
  let U := replicateCol Unit u
  let V := replicateRow Unit v
  have hUV : U * V = vecMulVec u v := (vecMulVec_eq Unit u v).symm
  have hinner : 1 + V * A⁻¹ * U =
      diagonal (fun _ : Unit => 1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
    dsimp only [U, V]
    rw [Matrix.mul_assoc, ← replicateCol_mulVec, replicateRow_mul_replicateCol]
    ext i j
    simp
  have hu : IsUnit (1 + V * A⁻¹ * U) := by
    rw [hinner, isUnit_iff_isUnit_det, det_unique]
    simpa using hd
  have h := add_mul_mul_inv_eq_sub A U 1 V hA isUnit_one (by simpa using hu)
  simp only [Matrix.mul_one, inv_one] at h
  have hinv : (1 + V * A⁻¹ * U)⁻¹ =
      Ring.inverse (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) • (1 : Matrix Unit Unit R) := by
    rw [hinner, inv_subsingleton, smul_one_eq_diagonal]
    simp
  rw [hUV, hinv] at h
  rw [h]
  congr 1
  simp only [Matrix.mul_smul, Matrix.mul_one, smul_mul, Matrix.mul_assoc,
    hUV, mul_vecMulVec, vecMulVec_mul]

/-- A rank-one update `A + u vᵀ` of an invertible matrix sends `A⁻¹ u` to
`(1 + vᵀ A⁻¹ u) u`. -/
theorem add_vecMulVec_mulVec_inv_mulVec {A : Matrix n n R} (hA : IsUnit A) (u v : n → R) :
    (A + vecMulVec u v) *ᵥ (A⁻¹ *ᵥ u) = (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) • u := by
  rw [add_mulVec, mulVec_mulVec, mul_nonsing_inv A ((isUnit_iff_isUnit_det A).1 hA), one_mulVec,
    vecMulVec_mulVec, add_smul, one_smul, op_smul_eq_smul]

/-- **Sherman–Morrison applied to the update column.** For invertible `A`, the inverse of the
rank-one update `A + u vᵀ` sends `u` to the multiple `A⁻¹ u / (1 + vᵀ A⁻¹ u)` of `A⁻¹ u`, where
the division is `Ring.inverse`. When `1 + vᵀ A⁻¹ u` is not a unit the update is singular and both
sides are `0`. -/
theorem inv_add_vecMulVec_mulVec {A : Matrix n n R} (hA : IsUnit A) (u v : n → R) :
    (A + vecMulVec u v)⁻¹ *ᵥ u = Ring.inverse (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) • (A⁻¹ *ᵥ u) := by
  by_cases hd : IsUnit (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))
  · have hB : IsUnit (A + vecMulVec u v).det :=
      (isUnit_iff_isUnit_det _).1 ((isUnit_add_vecMulVec_iff A hA u v).2 hd)
    have h := congrArg ((A + vecMulVec u v)⁻¹ *ᵥ ·) (add_vecMulVec_mulVec_inv_mulVec hA u v)
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hB, Matrix.one_mul,
      mulVec_smul] at h
    calc (A + vecMulVec u v)⁻¹ *ᵥ u
        = Ring.inverse (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) •
            (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) • ((A + vecMulVec u v)⁻¹ *ᵥ u) := by
          rw [smul_smul, Ring.inverse_mul_cancel _ hd, one_smul]
      _ = _ := by rw [← h]
  · have hB : ¬IsUnit (A + vecMulVec u v).det := by
      rwa [← isUnit_iff_isUnit_det, isUnit_add_vecMulVec_iff A hA]
    simp [nonsing_inv_apply_not_isUnit _ hB, Ring.inverse_non_unit _ hd]

/-- **Sherman–Morrison applied to the update column, with a scalar weight.** For invertible `A`,
the inverse of `A + t u vᵀ` sends `u` to `A⁻¹ u / (1 + t vᵀ A⁻¹ u)`, where the division is
`Ring.inverse`. -/
theorem inv_add_smul_vecMulVec_mulVec {A : Matrix n n R} (hA : IsUnit A) (t : R) (u v : n → R) :
    (A + t • vecMulVec u v)⁻¹ *ᵥ u = Ring.inverse (1 + t * (v ⬝ᵥ (A⁻¹ *ᵥ u))) • (A⁻¹ *ᵥ u) := by
  rw [← vecMulVec_smul, inv_add_vecMulVec_mulVec hA u (t • v), smul_dotProduct, smul_eq_mul]

end RankOne

section RankOneTrace

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- **Trace form of the Sherman–Morrison formula.** For invertible `A` with
`1 + vᵀ A⁻¹ u ≠ 0`, `tr (A + u vᵀ)⁻¹ = tr A⁻¹ - vᵀ A⁻² u / (1 + vᵀ A⁻¹ u)`. -/
theorem trace_inv_add_vecMulVec {A : Matrix n n K} (hA : IsUnit A) (u v : n → K)
    (hd : 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0) :
    (A + vecMulVec u v)⁻¹.trace =
      A⁻¹.trace - v ⬝ᵥ (A⁻¹ ^ 2 *ᵥ u) / (1 + v ⬝ᵥ (A⁻¹ *ᵥ u)) := by
  rw [inv_add_vecMulVec A hA u v (isUnit_iff_ne_zero.mpr hd)]
  simp [trace_vecMulVec, dotProduct_comm _ (v ᵥ* _), ← dotProduct_mulVec, sq, div_eq_inv_mul]

/-- **Trace of the inverse of a rank-one downdate.** For invertible `A` with
`t vᵀ A⁻¹ v ≠ 1`, `tr (A - t v vᵀ)⁻¹ = tr A⁻¹ + t vᵀ A⁻² v / (1 - t vᵀ A⁻¹ v)`. -/
theorem trace_inv_sub_smul_vecMulVec {A : Matrix n n K} (hA : IsUnit A) (t : K) (v : n → K)
    (h : t * (v ⬝ᵥ (A⁻¹ *ᵥ v)) ≠ 1) :
    (A - t • vecMulVec v v)⁻¹.trace =
      A⁻¹.trace + t * (v ⬝ᵥ (A⁻¹ ^ 2 *ᵥ v)) / (1 - t * (v ⬝ᵥ (A⁻¹ *ᵥ v))) := by
  have hden : 1 + v ⬝ᵥ (A⁻¹ *ᵥ (-t • v)) = 1 - t * (v ⬝ᵥ (A⁻¹ *ᵥ v)) := by
    simp only [mulVec_smul, dotProduct_smul, smul_eq_mul]
    ring
  rw [sub_eq_add_neg, ← neg_smul, ← smul_vecMulVec,
    trace_inv_add_vecMulVec hA _ _ (hden ▸ sub_ne_zero.mpr h.symm), hden]
  simp only [mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

end RankOneTrace

/-- The products `A * B` and `B * A` of rectangular matrices have the same `det (1 - · ^ k)` for
every positive power `k`, generalizing `Matrix.det_one_sub_mul_comm` (the case `k = 1`). -/
theorem det_one_sub_mul_pow_comm {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] [CommRing R] (A : Matrix m n R) (B : Matrix n m R) {k : ℕ} (hk : k ≠ 0) :
    det (1 - (A * B) ^ k) = det (1 - (B * A) ^ k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk
  rw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_pow_mul, Matrix.mul_assoc, det_one_sub_mul_comm,
    Matrix.mul_assoc, ← pow_succ]

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- The reciprocal of a diagonal entry `(A⁻¹) i i` of the inverse of a square matrix is the scalar
Schur complement of the principal block of `A` away from `i`, provided that block is invertible.
Both sides vanish when `A` is singular. -/
theorem inv_inv_apply_self_eq_sub (A : Matrix n n K) (i : n)
    (hB : IsUnit (A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K).det) :
    (A⁻¹ i i)⁻¹ =
      A i i - (fun a : {a // a ≠ i} ↦ A i a) ⬝ᵥ
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} K)⁻¹ *ᵥ fun b ↦ A b i) := by
  set B : Matrix {a // a ≠ i} {a // a ≠ i} K := A.submatrix (↑) (↑)
  set s := A i i - (fun a : {a // a ≠ i} ↦ A i a) ⬝ᵥ (B⁻¹ *ᵥ fun b ↦ A b i)
  let : Invertible B := invertibleOfIsUnitDet B hB
  let e := Equiv.sumCompl (· = i)
  have hdet : A.det = B.det * s := by
    have hblk : A.submatrix e e = fromBlocks (A.submatrix (↑) (↑)) (A.submatrix (↑) (↑))
        (A.submatrix (↑) (↑)) B := by
      ext (x | x) (y | y) <;> rfl
    rw [← det_submatrix_equiv_self e A, hblk, det_fromBlocks₂₂,
      det_unique (_ : Matrix {a // a = i} {a // a = i} K),
      show (default : {a // a = i}) = ⟨i, rfl⟩ from Subsingleton.elim _ _]
    congr 1
    simp only [s, Matrix.sub_apply, submatrix_apply, invOf_eq_nonsing_inv, Matrix.mul_apply,
      dotProduct,
      mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hadj : adjugate A i i = B.det := adjugate_apply_self_eq_det_submatrix A i
  have hB0 : B.det ≠ 0 := hB.ne_zero
  rw [inv_def, Matrix.smul_apply, hadj, hdet, Ring.inverse_eq_inv', smul_eq_mul, mul_comm,
    ← div_eq_mul_inv, inv_div, mul_div_cancel_left₀ s hB0]

/-- The reciprocal of a diagonal entry `(A⁻¹) i i` of the inverse of a positive-definite real
matrix is the scalar Schur complement of the principal block of `A` away from `i`. -/
theorem PosDef.inv_inv_apply_self_eq_sub {A : Matrix n n ℝ} (hA : A.PosDef) (i : n) :
    (A⁻¹ i i)⁻¹ =
      A i i - (fun a : {a // a ≠ i} ↦ A i a) ⬝ᵥ
        ((A.submatrix (↑) (↑) : Matrix {a // a ≠ i} {a // a ≠ i} ℝ)⁻¹ *ᵥ fun b ↦ A b i) :=
  A.inv_inv_apply_self_eq_sub i
    (isUnit_iff_ne_zero.2 (hA.submatrix Subtype.val_injective).det_pos.ne')

section SchurCompl

variable {m n R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

/-- The Schur complement `M₂₂ - M₂₁ M₁₁⁻¹ M₁₂` of the leading block `M₁₁` of a matrix `M` on
`m ⊕ n`. Mathlib's inverse of a matrix whose determinant is not a unit is `0`, and then the value
is the trailing block `M₂₂`. -/
noncomputable def schurCompl (M : Matrix (m ⊕ n) (m ⊕ n) R) : Matrix n n R :=
  M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂

/-- The Schur complement of `M` is `M₂₂ - M₂₁ M₁₁⁻¹ M₁₂`. -/
theorem schurCompl_def (M : Matrix (m ⊕ n) (m ⊕ n) R) :
    schurCompl M = M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ := by
  rw [schurCompl]

/-- The Schur complement of the block matrix `[[A, B], [C, D]]` is `D - C A⁻¹ B`. -/
@[simp]
theorem schurCompl_fromBlocks (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R)
    (D : Matrix n n R) : schurCompl (fromBlocks A B C D) = D - C * A⁻¹ * B := by
  simp [schurCompl_def]

variable [Fintype n] [DecidableEq n]

/-- **Schur's determinant formula.** If `det M₁₁` is a unit, then
`det M = det M₁₁ * det (schurCompl M)`. -/
theorem det_eq_det_toBlocks₁₁_mul_det_schurCompl {M : Matrix (m ⊕ n) (m ⊕ n) R}
    (h : IsUnit M.toBlocks₁₁.det) : M.det = M.toBlocks₁₁.det * (schurCompl M).det := by
  let := M.toBlocks₁₁.invertibleOfIsUnitDet h
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [det_fromBlocks₁₁, schurCompl_def, invOf_eq_nonsing_inv]

end SchurCompl

section BlockInverse

variable {m n α : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing α]

/-- If `fromBlocks A B C D` and `D` are invertible, so is the Schur complement `A - B D⁻¹ C`. This
is Mathlib's `Matrix.invertibleOfFromBlocks₂₂Invertible` with `IsUnit` in place of `Invertible`. -/
theorem isUnit_det_schur_of_fromBlocks₂₂ {A : Matrix m m α} {B : Matrix m n α}
    {C : Matrix n m α} {D : Matrix n n α} (h : IsUnit (fromBlocks A B C D).det)
    (hD : IsUnit D.det) : IsUnit (A - B * D⁻¹ * C).det := by
  let := D.invertibleOfIsUnitDet hD
  let := (fromBlocks A B C D).invertibleOfIsUnitDet h
  let := invertibleOfFromBlocks₂₂Invertible A B C D
  simpa only [invOf_eq_nonsing_inv] using isUnit_det_of_invertible (A - B * ⅟D * C)

/-- **The block-inverse formula** for `fromBlocks A B C D` with `D` invertible, through the Schur
complement `A - B D⁻¹ C`. This is Mathlib's `Matrix.invOf_fromBlocks₂₂_eq` with `⁻¹` in place
of `⅟`. -/
theorem inv_fromBlocks₂₂_eq {A : Matrix m m α} {B : Matrix m n α} {C : Matrix n m α}
    {D : Matrix n n α} (h : IsUnit (fromBlocks A B C D).det) (hD : IsUnit D.det) :
    (fromBlocks A B C D)⁻¹ = fromBlocks (A - B * D⁻¹ * C)⁻¹ (-((A - B * D⁻¹ * C)⁻¹ * B * D⁻¹))
      (-(D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹)) (D⁻¹ + D⁻¹ * C * (A - B * D⁻¹ * C)⁻¹ * B * D⁻¹) := by
  let := D.invertibleOfIsUnitDet hD
  let := (fromBlocks A B C D).invertibleOfIsUnitDet h
  let := invertibleOfFromBlocks₂₂Invertible A B C D
  simpa only [invOf_eq_nonsing_inv] using invOf_fromBlocks₂₂_eq A B C D

/-- **The block-inverse formula** for `fromBlocks A B C D` with `A` invertible, through the Schur
complement `D - C A⁻¹ B`. This is Mathlib's `Matrix.invOf_fromBlocks₁₁_eq` with `⁻¹` in place
of `⅟`. -/
theorem inv_fromBlocks₁₁_eq {A : Matrix m m α} {B : Matrix m n α} {C : Matrix n m α}
    {D : Matrix n n α} (h : IsUnit (fromBlocks A B C D).det) (hA : IsUnit A.det) :
    (fromBlocks A B C D)⁻¹ = fromBlocks (A⁻¹ + A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹ * C * A⁻¹)
      (-(A⁻¹ * B * (D - C * A⁻¹ * B)⁻¹)) (-((D - C * A⁻¹ * B)⁻¹ * C * A⁻¹))
      (D - C * A⁻¹ * B)⁻¹ := by
  let := A.invertibleOfIsUnitDet hA
  let := (fromBlocks A B C D).invertibleOfIsUnitDet h
  let := invertibleOfFromBlocks₁₁Invertible A B C D
  simpa only [invOf_eq_nonsing_inv] using invOf_fromBlocks₁₁_eq A B C D

variable {S : Matrix (m ⊕ n) (m ⊕ n) α}

/-- **The Schur complement through the inverse.** If `S` and its bottom-right block are
invertible, the inverse of the top-left block of `S⁻¹` is the Schur complement
`S₁₁ - S₁₂ S₂₂⁻¹ S₂₁`. -/
theorem inv_toBlocks₁₁_nonsing_inv (hS : IsUnit S.det) (h₂₂ : IsUnit S.toBlocks₂₂.det) :
    (S⁻¹.toBlocks₁₁)⁻¹ = S.toBlocks₁₁ - S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ * S.toBlocks₂₁ := by
  rw [← fromBlocks_toBlocks S] at hS
  conv_lhs => rw [← fromBlocks_toBlocks S, inv_fromBlocks₂₂_eq hS h₂₂, toBlocks_fromBlocks₁₁]
  exact nonsing_inv_nonsing_inv _ (isUnit_det_schur_of_fromBlocks₂₂ hS h₂₂)

/-- **The regression coefficient through the inverse.** If `S` and its bottom-right block are
invertible, `S₁₂ S₂₂⁻¹ = -(P₁₁⁻¹ P₁₂)` for the blocks of `P = S⁻¹`. -/
theorem toBlocks₁₂_mul_inv_toBlocks₂₂ (hS : IsUnit S.det) (h₂₂ : IsUnit S.toBlocks₂₂.det) :
    S.toBlocks₁₂ * S.toBlocks₂₂⁻¹ = -((S⁻¹.toBlocks₁₁)⁻¹ * S⁻¹.toBlocks₁₂) := by
  rw [← fromBlocks_toBlocks S] at hS
  conv_rhs => rw [← fromBlocks_toBlocks S, inv_fromBlocks₂₂_eq hS h₂₂, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂]
  rw [nonsing_inv_nonsing_inv _ (isUnit_det_schur_of_fromBlocks₂₂ hS h₂₂), Matrix.mul_neg,
    neg_neg, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _
      (isUnit_det_schur_of_fromBlocks₂₂ hS h₂₂)]

/-- **The first block of a block linear system.** If `S` and its top-left block are invertible,
then for `v = S⁻¹ b` and any `y`, `v₁ - S₁₁⁻¹ S₁₂ (y - v₂) = S₁₁⁻¹ (b₁ - S₁₂ y)`: the first block
row `S₁₁ v₁ + S₁₂ v₂ = b₁` of `S v = b`, solved for `v₁` after replacing `v₂` by `y`. -/
theorem inv_mulVec_comp_inl_sub (hS : IsUnit S.det) (h₁₁ : IsUnit S.toBlocks₁₁.det)
    (b : m ⊕ n → α) (y : n → α) :
    (S⁻¹ *ᵥ b) ∘ Sum.inl - (S.toBlocks₁₁⁻¹ * S.toBlocks₁₂) *ᵥ (y - (S⁻¹ *ᵥ b) ∘ Sum.inr) =
      S.toBlocks₁₁⁻¹ *ᵥ (b ∘ Sum.inl - S.toBlocks₁₂ *ᵥ y) := by
  -- the first block of `b = S (S⁻¹ b)`
  have hb : b ∘ Sum.inl = S.toBlocks₁₁ *ᵥ ((S⁻¹ *ᵥ b) ∘ Sum.inl) +
      S.toBlocks₁₂ *ᵥ ((S⁻¹ *ᵥ b) ∘ Sum.inr) := by
    rw [← mulVec_comp_inl, mulVec_nonsing_inv_mulVec hS]
  rw [hb]
  simp only [mulVec_sub, mulVec_add, nonsing_inv_mulVec_mulVec h₁₁, ← mulVec_mulVec]
  abel

end BlockInverse

/-- The top-left block of a positive-definite matrix over a field has unit determinant. -/
theorem PosDef.isUnit_det_toBlocks₁₁ {m n K : Type*} [Fintype m] [DecidableEq m] [Field K]
    [PartialOrder K] [StarRing K] {S : Matrix (m ⊕ n) (m ⊕ n) K} (hS : S.PosDef) :
    IsUnit S.toBlocks₁₁.det :=
  (isUnit_iff_isUnit_det _).1 (hS.submatrix Sum.inl_injective).isUnit

/-- The bottom-right block of a positive-definite matrix over a field has unit determinant. -/
theorem PosDef.isUnit_det_toBlocks₂₂ {m n K : Type*} [Fintype n] [DecidableEq n] [Field K]
    [PartialOrder K] [StarRing K] {S : Matrix (m ⊕ n) (m ⊕ n) K} (hS : S.PosDef) :
    IsUnit S.toBlocks₂₂.det :=
  (isUnit_iff_isUnit_det _).1 (hS.submatrix Sum.inr_injective).isUnit

end Matrix
