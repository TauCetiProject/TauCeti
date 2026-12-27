/-
Copyright (c) 2026 Bora Basa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bora Basa
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.RowMajor
import TauCeti.Analysis.InnerProductSpace.Conjugation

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

/-- The inner product in two-by-two entry coordinates, grouped by rows. -/
public theorem inner_fin_two_prod_fin_two (x y : EuclideanSpace 𝕜 (Fin 2 × Fin 2)) :
    inner 𝕜 x y =
      conj (x (0, 0)) * y (0, 0) + conj (x (0, 1)) * y (0, 1) +
        (conj (x (1, 0)) * y (1, 0) + conj (x (1, 1)) * y (1, 1)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_prod_type, Fin.sum_univ_two]

/-- Conjugate transpose as a conjugate-linear isometry of the Euclidean entry spaces. -/
public noncomputable def conjTransposeₗᵢ :
    EuclideanSpace 𝕜 (m × n) ≃ₗᵢ⋆[𝕜] EuclideanSpace 𝕜 (n × m) :=
  (basisFun (m × n) 𝕜).conjugation.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 𝕜 𝕜 (Equiv.prodComm m n))

/-- The entry in position `(i, j)` is the conjugate of the entry in position `(j, i)`. -/
@[simp] public theorem conjTransposeₗᵢ_apply (x : EuclideanSpace 𝕜 (m × n)) (i : n) (j : m) :
    conjTransposeₗᵢ x (i, j) = conj (x (j, i)) := by
  simp [conjTransposeₗᵢ, Equiv.piCongrLeft', RCLike.star_def]

/-- Reshaping the adjoint vector gives the conjugate transpose of the reshaped vector. -/
@[simp] public theorem toMatrix_conjTransposeₗᵢ (x : EuclideanSpace 𝕜 (m × n)) :
    toMatrix (conjTransposeₗᵢ x) = (toMatrix x)ᴴ := by
  ext i j
  simp [RCLike.star_def]

/-- Taking the coordinate adjoint twice recovers the original vector. -/
@[simp] public theorem conjTransposeₗᵢ_conjTransposeₗᵢ (x : EuclideanSpace 𝕜 (m × n)) :
    conjTransposeₗᵢ (conjTransposeₗᵢ x) = x := by
  apply toMatrix.injective
  simp

/-- The adjoint with the two index types reversed is the inverse adjoint. -/
@[simp] public theorem conjTransposeₗᵢ_symm :
    (conjTransposeₗᵢ : EuclideanSpace 𝕜 (m × n) ≃ₗᵢ⋆[𝕜] _).symm = conjTransposeₗᵢ := by
  ext1 x
  apply conjTransposeₗᵢ.injective
  simp

end EuclideanSpace
