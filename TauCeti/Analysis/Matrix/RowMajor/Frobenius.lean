/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.RowMajor

/-!
# Hilbert–Schmidt coordinates for matrices

Under `EuclideanSpace.toMatrix` the inner product of entry vectors is the trace pairing.
This realizes conjugate transpose as a conjugate-linear isometry between the two coordinate
spaces, including for rectangular matrices.
-/

open scoped Matrix ComplexConjugate

namespace EuclideanSpace

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- In matrix coordinates the Euclidean inner product is the Hilbert–Schmidt pairing. -/
public theorem inner_eq_trace_toMatrix (x y : EuclideanSpace 𝕜 (m × n)) :
    inner 𝕜 x y = Matrix.trace ((toMatrix x)ᴴ * toMatrix y) := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.frobenius_inner_def]
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, toMatrix_apply]

/-- Conjugate transpose as a conjugate-linear isometry of the Euclidean entry spaces. -/
public noncomputable def matrixAdjoint :
    EuclideanSpace 𝕜 (m × n) ≃ₗᵢ⋆[𝕜] EuclideanSpace 𝕜 (n × m) := by
  let e : EuclideanSpace 𝕜 (m × n) ≃ₗ[𝕜] Matrix m n 𝕜 :=
    toMatrix.toLinearEquiv ⟨toMatrix_add, toMatrix_smul⟩
  let f : EuclideanSpace 𝕜 (n × m) ≃ₗ[𝕜] Matrix n m 𝕜 :=
    toMatrix.toLinearEquiv ⟨toMatrix_add, toMatrix_smul⟩
  let J := (e.trans (Matrix.conjTransposeLinearEquiv m n 𝕜 𝕜)).trans f.symm
  refine ⟨J, fun x => ?_⟩
  have h : toMatrix (J x) = (toMatrix x)ᴴ := f.apply_symm_apply _
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜),
    inner_eq_trace_toMatrix, inner_eq_trace_toMatrix, h, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm]

/-- Reshaping the adjoint vector gives the conjugate transpose of the reshaped vector. -/
@[simp] public theorem toMatrix_matrixAdjoint (x : EuclideanSpace 𝕜 (m × n)) :
    toMatrix (matrixAdjoint x) = (toMatrix x)ᴴ :=
  toMatrix.apply_symm_apply _

/-- The entry in position `(i, j)` is the conjugate of the entry in position `(j, i)`. -/
@[simp] public theorem matrixAdjoint_apply (x : EuclideanSpace 𝕜 (m × n)) (i : n) (j : m) :
    matrixAdjoint x (i, j) = conj (x (j, i)) := by
  rw [← toMatrix_apply, toMatrix_matrixAdjoint, Matrix.conjTranspose_apply, toMatrix_apply,
    RCLike.star_def]

/-- Taking the coordinate adjoint twice recovers the original vector. -/
@[simp] public theorem matrixAdjoint_matrixAdjoint (x : EuclideanSpace 𝕜 (m × n)) :
    matrixAdjoint (matrixAdjoint x) = x := by
  apply toMatrix.injective
  simp

/-- The adjoint with the two index types reversed is the inverse adjoint. -/
@[simp] public theorem matrixAdjoint_symm :
    (matrixAdjoint : EuclideanSpace 𝕜 (m × n) ≃ₗᵢ⋆[𝕜] _).symm = matrixAdjoint := by
  ext1 x
  apply matrixAdjoint.injective
  simp

end EuclideanSpace
