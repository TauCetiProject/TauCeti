/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The columns of a matrix as Euclidean vectors

For a matrix `X : Matrix m ι 𝕜`, read as a design with rows indexed by observations `m` and
columns indexed by covariates `ι`, the `j`-th column `Matrix.col X j` is a vector of
`EuclideanSpace 𝕜 m`. This file names that vector and records its entries, its squared norm and
its inner products.

## Main definitions

* `Matrix.designCol X j`: the `j`-th column `Matrix.col X j` of `X`, as a vector of
  `EuclideanSpace 𝕜 m`.

## Main results

* `Matrix.designCol_apply`, `Matrix.norm_designCol_sq`, `Matrix.inner_designCol`: entries, squared
  norm and inner products of a column; `⟪X_j, ε⟫` is the `j`-th coordinate of `Xᵀε`.
* `Matrix.inner_designCol_designCol`, `Matrix.inner_designCol_designCol_eq_transpose_mul`: the
  inner product of two columns is `∑ i, X i j * X i k`, the `(j, k)` entry of the Gram matrix
  `Xᵀ * X`.
-/

public section

noncomputable section

open scoped RealInnerProductSpace Matrix

namespace Matrix

variable {𝕜 m ι : Type*}

/-- The `j`-th column `Matrix.col X j` of a design `X`, as a vector of `EuclideanSpace 𝕜 m`. -/
def designCol (X : Matrix m ι 𝕜) (j : ι) : EuclideanSpace 𝕜 m :=
  WithLp.toLp 2 (X.col j)

/-- The `j`-th column of `X` is the column function `X.col j`, as a Euclidean vector. -/
theorem designCol_def (X : Matrix m ι 𝕜) (j : ι) : X.designCol j = WithLp.toLp 2 (X.col j) := by
  rfl

/-- The `i`-th entry of the `j`-th column of `X` is `X i j`. -/
@[simp]
theorem designCol_apply (X : Matrix m ι 𝕜) (j : ι) (i : m) : X.designCol j i = X i j := by
  rw [designCol_def, WithLp.ofLp_toLp, col_apply]

variable [Fintype m]

/-- The squared norm of a column is the sum of the squares of its entries. -/
theorem norm_designCol_sq (X : Matrix m ι ℝ) (j : ι) : ‖X.designCol j‖ ^ 2 = ∑ i, X i j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

/-- The inner product of the `j`-th column of `X` with `ε` is the `j`-th coordinate of `Xᵀε`. -/
theorem inner_designCol [DecidableEq m] (X : Matrix m ι ℝ) (j : ι) (ε : EuclideanSpace ℝ m) :
    ⟪X.designCol j, ε⟫ = toEuclideanLin Xᵀ ε j := by
  simp [PiLp.inner_apply, mulVec, dotProduct, mul_comm]

/-- The inner product of two columns is the sum of the products of their entries. -/
theorem inner_designCol_designCol (X : Matrix m ι ℝ) (j k : ι) :
    ⟪X.designCol j, X.designCol k⟫ = ∑ i, X i j * X i k := by
  simp [PiLp.inner_apply, mul_comm]

/-- The inner product of the `j`-th and `k`-th columns of `X` is the `(j, k)` entry of the Gram
matrix `Xᵀ * X`. -/
theorem inner_designCol_designCol_eq_transpose_mul (X : Matrix m ι ℝ) (j k : ι) :
    ⟪X.designCol j, X.designCol k⟫ = (Xᵀ * X) j k := by
  rw [inner_designCol_designCol, Matrix.mul_apply]
  simp

end Matrix
