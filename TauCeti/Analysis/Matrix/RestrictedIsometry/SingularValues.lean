/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SingularValues.Least
public import TauCeti.Analysis.Matrix.RestrictedIsometry
import TauCeti.Analysis.Matrix.SingularValues.GramDeviation

/-!
# Restricted Gram deviations from extreme singular values

Applied to the column submatrix `A_S` of a real matrix `A`, the bound
`‖Bᴴ B - 1‖ ≤ max (σ_max(B)² - 1) (1 - σ_min(B)²)`
(`Matrix.l2_opNorm_conjTranspose_mul_self_sub_one_le_max`) bounds the Gram deviation
`‖A_Sᵀ A_S - 1‖`, and so the restricted isometry constants, by tail bounds for the extreme
singular values of the submatrices.

## Main results

* `Matrix.restrictedGramDeviation_le_max`: the bound of the Gram deviation of the columns in `S`
  by the extreme singular values of the column submatrix.

## References

* S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser,
  2013, proof of Thm 9.27 (p. 292).
-/

public section

namespace Matrix

/-- The Gram deviation `‖A_Sᵀ A_S - 1‖` of the columns of `A` in `S` is at most the larger of
`σ_max(A_S)² - 1` and `1 - σ_min(A_S)²`, where `σ_max` is the singular value of index `0` and
`σ_min` the minimal stretch of the column submatrix `A_S`. -/
theorem restrictedGramDeviation_le_max {m ι : Type*} [Fintype m] [DecidableEq ι]
    (A : Matrix m ι ℝ) (S : Finset ι) :
    (A.restrictedGramDeviation S : ℝ) ≤
      max ((toEuclideanLin (A.submatrix id (Subtype.val : S → ι))).singularValues 0 ^ 2 - 1)
        (1 - (toEuclideanLin (A.submatrix id (Subtype.val : S → ι))).minimalStretch ^ 2) := by
  rw [coe_restrictedGramDeviation, ← conjTranspose_eq_transpose_of_trivial]
  exact l2_opNorm_conjTranspose_mul_self_sub_one_le_max _

end Matrix
