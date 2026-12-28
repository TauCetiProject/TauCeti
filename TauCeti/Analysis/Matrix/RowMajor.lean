/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Reshaping Euclidean vectors into matrices

A vector `x` of `EuclideanSpace 𝕜 (m × n)` is reshaped into the `m × n` matrix
`EuclideanSpace.toMatrix x` with entries `x (i, j)`, reading coordinate `(i, j)` as entry
`(i, j)`. This is how a matrix with independent standard Gaussian entries is obtained from the
standard Gaussian measure of a Euclidean space. As a function it is the inverse of the row-major
flattening `TauCeti.matrixRowMajorMeasurableEquiv 2`
(`TauCeti.coe_matrixRowMajorMeasurableEquiv_two_symm`, in
`TauCeti.Analysis.Matrix.MeasurableSpace`), here with the linear and topological API of
`EuclideanSpace` and no measurability assumptions on the entries.

## Main definitions

* `EuclideanSpace.toMatrix`: the equivalence sending `x` to the matrix with entries `x (i, j)`.

## Main results

* `EuclideanSpace.toMatrix_symm_apply`: the inverse of `toMatrix` is
  `A ↦ WithLp.toLp 2 fun q ↦ A q.1 q.2`.
* `EuclideanSpace.toMatrix_add`, `EuclideanSpace.toMatrix_smul`: `toMatrix` is additive and
  commutes with scalar multiplication.
* `EuclideanSpace.continuous_toMatrix`: `toMatrix` is continuous.
-/

public section

namespace EuclideanSpace

variable {𝕜 m n : Type*}

/-- The reshaping of `x` in `EuclideanSpace 𝕜 (m × n)` into the `m × n` matrix with entries
`x (i, j)`, as an equivalence: forget the `L²` structure, curry, and read the result as a matrix. -/
def toMatrix : EuclideanSpace 𝕜 (m × n) ≃ Matrix m n 𝕜 :=
  (WithLp.equiv 2 (m × n → 𝕜)).trans ((Equiv.curry m n 𝕜).trans Matrix.of)

@[simp]
theorem toMatrix_apply (x : EuclideanSpace 𝕜 (m × n)) (i : m) (j : n) :
    toMatrix x i j = x (i, j) :=
  (rfl)

/-- The inverse of `toMatrix` sends a matrix `A` to the vector with entries `A i j`. -/
@[simp]
theorem toMatrix_symm_apply (A : Matrix m n 𝕜) :
    toMatrix.symm A = WithLp.toLp 2 fun q : m × n ↦ A q.1 q.2 :=
  (rfl)

@[simp]
theorem toMatrix_zero [AddCommGroup 𝕜] : toMatrix (0 : EuclideanSpace 𝕜 (m × n)) = 0 :=
  (rfl)

@[simp]
theorem toMatrix_add [AddCommGroup 𝕜] (x y : EuclideanSpace 𝕜 (m × n)) :
    toMatrix (x + y) = toMatrix x + toMatrix y :=
  (rfl)

@[simp]
theorem toMatrix_neg [AddCommGroup 𝕜] (x : EuclideanSpace 𝕜 (m × n)) :
    toMatrix (-x) = -toMatrix x :=
  (rfl)

@[simp]
theorem toMatrix_sub [AddCommGroup 𝕜] (x y : EuclideanSpace 𝕜 (m × n)) :
    toMatrix (x - y) = toMatrix x - toMatrix y :=
  (rfl)

@[simp]
theorem toMatrix_smul {R : Type*} [SMul R 𝕜] (c : R) (x : EuclideanSpace 𝕜 (m × n)) :
    toMatrix (c • x) = c • toMatrix x :=
  (rfl)

/-- `toMatrix` is continuous for the entrywise topology of matrices. -/
@[fun_prop]
theorem continuous_toMatrix [TopologicalSpace 𝕜] :
    Continuous ⇑(toMatrix : EuclideanSpace 𝕜 (m × n) ≃ Matrix m n 𝕜) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (i, j)

/-- Applying a reshaped matrix to a fixed vector depends continuously on the entries. -/
@[fun_prop]
theorem continuous_toEuclideanLin_toMatrix [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (a : EuclideanSpace 𝕜 n) :
    Continuous (fun x : EuclideanSpace 𝕜 (m × n) ↦ (toMatrix x).toEuclideanLin a) := by
  simp only [Matrix.toLpLin_apply]
  fun_prop

end EuclideanSpace
