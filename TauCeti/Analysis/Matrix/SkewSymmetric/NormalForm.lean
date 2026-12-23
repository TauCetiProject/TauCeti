/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Star
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Bipartite
import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Even
import TauCeti.Analysis.Matrix.EuclideanLin.Transpose
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence

/-!
# Orthogonal normal form of real skew-symmetric matrices

`Matrix.exists_isSkewNormalForm` puts a real skew-symmetric matrix of even size into consecutive
blocks `[[0, ε k], [-ε k, 0]]` with `ε k ≥ 0`, including zero blocks for the kernel. The rows
of the orthogonal matrix `W` are the vectors of the paired basis supplied by
`LinearMap.exists_orthonormalBasis_apply_eq_smul_of_skew`. As in the unitary diagonalization
of complex normal matrices in `TauCeti.Analysis.Matrix.Normal`, the change of coordinates uses
`basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix`.

The block moduli give the absolute value of the Pfaffian, while the orientation of `W` gives
its sign when the Pfaffian is nonzero. This is the sign used for ground-state parity of a
quadratic Majorana Hamiltonian.

## References

* H. E. Haber, *Notes on antisymmetric matrices and the pfaffian*, Theorems 1 and 3.
* A. Yu. Kitaev, *Unpaired Majorana fermions in quantum wires*, (12), (19) and (21).
-/

public section

open TauCeti
open scoped InnerProductSpace

namespace Matrix

variable {N : ℕ}

/-- `W` brings `A` to its real skew-symmetric normal form with nonnegative block moduli `ε`.
The two coordinates of each block are consecutive, not in separate halves of the index set. -/
structure IsSkewNormalForm (A W : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (ε : Fin N → ℝ) : Prop where
  /-- The change of coordinates is orthogonal. -/
  orthogonal : W ∈ orthogonalGroup (Fin (2 * N)) ℝ
  /-- The upper right entry of every block is nonnegative. -/
  nonneg : ∀ k, 0 ≤ ε k
  /-- The transformed matrix has the prescribed two-dimensional blocks. -/
  mul_mul_transpose : W * A * Wᵀ = bipartiteSkew (diagonal ε)

/-- **Real skew-symmetric normal form** in even size, without a nonsingularity assumption. -/
theorem exists_isSkewNormalForm (A : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (hA : Aᵀ = -A) :
    ∃ W ε, A.IsSkewNormalForm W ε := by
  have hT (x y) : ⟪A.toEuclideanLin x, y⟫_ℝ = -⟪x, A.toEuclideanLin y⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_inner_transpose, hA, map_neg, LinearMap.neg_apply,
      inner_neg_left, neg_neg]
  obtain ⟨b, ε, hε, hb⟩ := A.toEuclideanLin.exists_orthonormalBasis_apply_eq_smul_of_skew
    hT (finrank_euclideanSpace_fin (n := 2 * N))
  let s := EuclideanSpace.basisFun (Fin (2 * N)) ℝ
  let W := b.toBasis.toMatrix s.toBasis
  have hW : W ∈ orthogonalGroup _ ℝ := b.toMatrix_orthonormalBasis_mem_orthogonal s
  refine ⟨W, ε, hW, hε, ?_⟩
  have ht : Wᵀ = s.toBasis.toMatrix b.toBasis :=
    left_inv_eq_right_inv ((mem_orthogonalGroup_iff' _ _).mp hW)
      (b.toBasis.toMatrix_mul_toMatrix_flip s.toBasis)
  have hmatrix : W * A * Wᵀ = LinearMap.toMatrix b.toBasis b.toBasis A.toEuclideanLin := by
    have hs : LinearMap.toMatrix s.toBasis s.toBasis A.toEuclideanLin = A := by
      rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
    rw [ht]
    simpa only [hs] using basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      b.toBasis s.toBasis b.toBasis s.toBasis A.toEuclideanLin
  rw [hmatrix]
  apply submatrix_injective (finSumFinInterleaveEquiv N).surjective
    (finSumFinInterleaveEquiv N).surjective
  ext (i | i) (j | j) <;> by_cases hij : i = j <;>
    simp [LinearMap.toMatrix_apply, (hb j).1, (hb j).2, hij, eq_comm]

namespace IsSkewNormalForm

variable {A W : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {ε : Fin N → ℝ}

/-- Recover the original matrix by the inverse orthogonal change of coordinates. -/
theorem eq_transpose_mul_mul (h : A.IsSkewNormalForm W ε) :
    A = Wᵀ * bipartiteSkew (diagonal ε) * W := by
  have hw := (mem_orthogonalGroup_iff' _ _).mp h.orthogonal
  simp only [← h.mul_mul_transpose, Matrix.mul_assoc, hw, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hw, Matrix.one_mul]

/-- A matrix admitting this normal form is skew-symmetric. -/
theorem transpose_eq_neg (h : A.IsSkewNormalForm W ε) : Aᵀ = -A := by
  rw [h.eq_transpose_mul_mul]
  simpa only [transpose_transpose] using
    transpose_mul_mul_transpose_eq_neg Wᵀ (bipartiteSkew_transpose (diagonal ε))

/-- The Pfaffian is the product of the block moduli times the orientation of `W`. -/
theorem pfaffian_eq (h : A.IsSkewNormalForm W ε) : A.pfaffian = W.det * ∏ k, ε k := by
  have hd := diag_eq_zero_of_transpose_eq_neg h.transpose_eq_neg (fun _ ↦ add_self_eq_zero.mp)
  have hp := pfaffian_mul_mul_transpose W A h.transpose_eq_neg hd
  rw [h.mul_mul_transpose, pfaffian_bipartiteSkew, det_diagonal] at hp
  rw [hp, ← mul_assoc, det_mul_self_of_mem_orthogonalGroup h.orthogonal, one_mul]

/-- The product of the nonnegative block moduli is independent of the choice of `W`. -/
theorem abs_pfaffian_eq (h : A.IsSkewNormalForm W ε) : |A.pfaffian| = ∏ k, ε k := by
  rw [h.pfaffian_eq, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun k _ ↦ h.nonneg k)]
  rcases det_eq_one_or_neg_one_of_mem_orthogonalGroup h.orthogonal with hw | hw <;> simp [hw]

/-- When the Pfaffian is nonzero it determines the orientation of every normalizing matrix. -/
theorem det_eq_sign_pfaffian (h : A.IsSkewNormalForm W ε) (hne : A.pfaffian ≠ 0) :
    W.det = (SignType.sign A.pfaffian : ℝ) := by
  apply mul_right_cancel₀ (abs_ne_zero.mpr hne)
  rw [sign_mul_abs, h.abs_pfaffian_eq, ← h.pfaffian_eq]

end IsSkewNormalForm

end Matrix
