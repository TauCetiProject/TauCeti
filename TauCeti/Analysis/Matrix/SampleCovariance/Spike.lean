/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SampleSecondMoment
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations

/-!
# Spiked data matrices and their companions

A spike `ℓ` in the population covariance `T = diag(1, …, ℓ, …, 1)` replaces a data matrix `X` by
`T^{1/2} X`, that is, it multiplies one row of `X` by `√ℓ`. The sample covariance `X Xᴴ / n` then
becomes `T^{1/2} (X Xᴴ / n) T^{1/2}`.

The companion `Xᴴ X / n` of the sample covariance is a sum over the rows of the data matrix, so it
separates the rows. If the row `0` is spiked, then the companion is the companion of the other rows
plus `ℓ u uᴴ`, where `uᴴ` is the row `0` of `X` divided by `√n`. A spike in the population
covariance is therefore an additive rank-one perturbation of the companion.

## Main results

* `Matrix.spikedData`: the data matrix `T^{1/2} X` of a population with one spike.
* `Matrix.spikedData_eq_diagonal_mul`, `Matrix.sampleCovariance_spikedData`: it is the product of
  the diagonal matrix `T^{1/2}` with `X`, and its sample covariance is `T^{1/2} (X Xᴴ / n) T^{1/2}`.
* `Matrix.conjTranspose_mul_self_spikedData_zero`: the rank-one decomposition of the companion of a
  spiked data matrix.

## References

* J. Yao, S. Zheng, Z. Bai, *Large Sample Covariance Matrices and High-Dimensional Data Analysis*,
  Cambridge University Press, 2015, §11.2.
-/

public section

namespace Matrix

variable {𝕜 p n : Type*} [RCLike 𝕜]

section SpikedData

variable [DecidableEq p]

/-- The data matrix `T^{1/2} X` for the spiked population covariance `T = diag(1, …, ℓ, …, 1)` with
the entry `ℓ ≥ 0` in position `i₀`; that is, the data matrix `X` with its row `i₀` multiplied by
`√ℓ`. For `ℓ < 0`, where `√ℓ = 0`, it is the data matrix for the spike `0`. The row and column types
may be infinite; for a finite row type, `Matrix.spikedData_eq_diagonal_mul` gives the matrix
product. -/
noncomputable def spikedData (i₀ : p) (ℓ : ℝ) (X : Matrix p n 𝕜) : Matrix p n 𝕜 :=
  X.updateRow i₀ (((√ℓ : ℝ) : 𝕜) • X.row i₀)

/-- The defining formula of `spikedData`. -/
theorem spikedData_def (i₀ : p) (ℓ : ℝ) (X : Matrix p n 𝕜) :
    spikedData i₀ ℓ X = X.updateRow i₀ (((√ℓ : ℝ) : 𝕜) • X.row i₀) :=
  (rfl)

/-- The entries of the spiked row are multiplied by `√ℓ`. -/
@[simp]
theorem spikedData_apply_self (i₀ : p) (ℓ : ℝ) (X : Matrix p n 𝕜) (j : n) :
    spikedData i₀ ℓ X i₀ j = ((√ℓ : ℝ) : 𝕜) * X i₀ j := by
  rw [spikedData_def, updateRow_self, Pi.smul_apply, row_apply, smul_eq_mul]

/-- The rows other than the spiked one are unchanged. -/
@[simp]
theorem spikedData_apply_of_ne {i₀ i : p} (hi : i ≠ i₀) (ℓ : ℝ) (X : Matrix p n 𝕜) (j : n) :
    spikedData i₀ ℓ X i j = X i j := by
  rw [spikedData_def, updateRow_ne hi]

/-- The spike `1` does not change the data matrix. -/
@[simp]
theorem spikedData_one (i₀ : p) (X : Matrix p n 𝕜) : spikedData i₀ 1 X = X := by
  simp [spikedData_def, row_def]

/-- A negative spike acts as the spike `0`, since `√ℓ = 0` for `ℓ ≤ 0`. -/
theorem spikedData_of_nonpos (i₀ : p) {ℓ : ℝ} (hℓ : ℓ ≤ 0) (X : Matrix p n 𝕜) :
    spikedData i₀ ℓ X = spikedData i₀ 0 X := by
  rw [spikedData_def, spikedData_def, Real.sqrt_eq_zero_of_nonpos hℓ, Real.sqrt_zero]

/-- A real star-algebra homomorphism commutes with the spiking of a data matrix. -/
@[simp]
theorem spikedData_map {𝕜' : Type*} [RCLike 𝕜'] (i₀ : p) (ℓ : ℝ) (X : Matrix p n 𝕜)
    (f : 𝕜 →⋆ₐ[ℝ] 𝕜') : spikedData i₀ ℓ (X.map f) = (spikedData i₀ ℓ X).map f := by
  have hf : f ((√ℓ : ℝ) : 𝕜) = ((√ℓ : ℝ) : 𝕜') := f.toAlgHom.commutes √ℓ
  rw [spikedData_def, spikedData_def, map_updateRow]
  congr 1
  ext j
  simp only [Pi.smul_apply, row_apply, map_apply, Function.comp_apply, smul_eq_mul, map_mul, hf]

variable [Fintype p]

/-- For a finite row type, `spikedData i₀ ℓ X` is the product `T^{1/2} X` with the diagonal matrix
`T = diag(1, …, ℓ, …, 1)`. -/
theorem spikedData_eq_diagonal_mul (i₀ : p) (ℓ : ℝ) (X : Matrix p n 𝕜) :
    spikedData i₀ ℓ X = diagonal (fun i ↦ ((√((Pi.mulSingle i₀ ℓ : p → ℝ) i) : ℝ) : 𝕜)) * X := by
  rw [spikedData_def, ← rowScale_mul, rowScale,
    Pi.mulSingle_op (fun _ (t : ℝ) ↦ ((√t : ℝ) : 𝕜)) (fun _ ↦ by simp) i₀ ℓ]

/-- The sample covariance of a spiked data matrix is `T^{1/2} (X Xᴴ / n) T^{1/2}`. -/
theorem sampleCovariance_spikedData [Fintype n] (i₀ : p) (ℓ : ℝ) (X : Matrix p n 𝕜) :
    sampleCovariance (spikedData i₀ ℓ X) =
      diagonal (fun i ↦ ((√((Pi.mulSingle i₀ ℓ : p → ℝ) i) : ℝ) : 𝕜)) * sampleCovariance X *
        diagonal (fun i ↦ ((√((Pi.mulSingle i₀ ℓ : p → ℝ) i) : ℝ) : 𝕜)) := by
  have hstar : star (fun i ↦ ((√((Pi.mulSingle i₀ ℓ : p → ℝ) i) : ℝ) : 𝕜)) =
      fun i ↦ ((√((Pi.mulSingle i₀ ℓ : p → ℝ) i) : ℝ) : 𝕜) := by
    funext i
    simp
  simp only [sampleCovariance_def, spikedData_eq_diagonal_mul, conjTranspose_mul,
    diagonal_conjTranspose, hstar, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end SpikedData

/-- **The companion of a spiked data matrix.** Let `ℓ ≥ 0`. The unnormalized companion of the data
matrix `X` with the row `0` spiked by `ℓ` is that of the other rows of `X`, plus the rank-one matrix
`ℓ x xᴴ`, where `xᴴ` is the row `0` of `X`. -/
theorem conjTranspose_mul_self_spikedData_zero {m : ℕ} (X : Matrix (Fin (m + 1)) n 𝕜) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) :
    (spikedData 0 ℓ X)ᴴ * spikedData 0 ℓ X =
      (X.submatrix Fin.succ id)ᴴ * X.submatrix Fin.succ id +
        (ℓ : 𝕜) • vecMulVec (star (X 0)) (X 0) := by
  have hsq : ((√ℓ : ℝ) : 𝕜) * ((√ℓ : ℝ) : 𝕜) = ℓ := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hℓ]
  have hsucc (i : Fin m) (j : n) : spikedData 0 ℓ X i.succ j = X i.succ j :=
    spikedData_apply_of_ne (Fin.succ_ne_zero i) ℓ X j
  ext a b
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_succ,
    conjTranspose_apply, submatrix_apply, vecMulVec_apply, id_eq, smul_eq_mul, hsucc,
    spikedData_apply_self, Pi.star_apply, RCLike.star_def, map_mul, RCLike.conj_ofReal,
    ← hsq]
  ring

end Matrix
