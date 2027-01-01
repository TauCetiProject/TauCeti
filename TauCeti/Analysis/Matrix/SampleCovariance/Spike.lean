/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SampleCovariance.Companion
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Spiked data matrices and their companions

A spike `ℓ` in the population covariance `T = diag(1, …, ℓ, …, 1)` replaces a data matrix `X` by
`T^{1/2} X`, that is, it multiplies one row of `X` by `√ℓ`. The sample covariance `X Xᴴ / n` then
becomes `T^{1/2} (X Xᴴ / n) T^{1/2}`.

The companion `Xᴴ X / n` of the sample covariance is a sum over the rows of the data matrix, so it
separates the rows. If the row `0` is spiked, then the companion is the companion of the other rows
plus `ℓ u uᴴ`, where `uᴴ` is the row `0` of `X` divided by `√n`. A spike in the population
covariance is therefore an additive rank-one perturbation of the companion.

More generally, let `T` be diagonal with entries `τ`, of which finitely many differ from `1`. Then
the companion of `T^{1/2} X` is that of the rows with `τ = 1` plus a perturbation whose rank is at
most the number of other rows, and its functional calculus gives the functions `x ↦ g x * x` of the
sample covariance of `T^{1/2} X`. Since `√τ = 0` for `τ ≤ 0`, a negative entry acts as `0`.

## Main results

* `Matrix.spikedData`: the data matrix `T^{1/2} X` of a population with one spike.
* `Matrix.spikedData_eq_diagonal_mul`, `Matrix.sampleCovariance_spikedData`: it is the product of
  the diagonal matrix `T^{1/2}` with `X`, and its sample covariance is `T^{1/2} (X Xᴴ / n) T^{1/2}`.
* `Matrix.mul_re_star_dotProduct_sampleCovariance_spikedData_mulVec_le`: the largest eigenvalue for
  one spike bounds the quadratic form for another.
* `Matrix.sampleCovarianceCompanion_diagonal_sqrt_mul`: the companion of `T^{1/2} X`, decomposed.
* `Matrix.cfc_mul_id_sampleCovariance_diagonal_sqrt_mul_apply`: the entries of the functions
  `x ↦ g x * x` of the sample covariance of `T^{1/2} X`.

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

/-- **Comparison of two spikes.** Let `S` and `S'` be the sample covariances of `X` with the row
`i₀` spiked by `ℓ ≥ 0` and by `ℓ' ≥ 0`, and let `Λ'` be the largest eigenvalue of `S'`. Then
`ℓ' eᴴ S e ≤ Λ' (ℓ' ‖e‖² - (ℓ' - ℓ) ‖e i₀‖²)`. If `e` is a unit eigenvector of `S` for its largest
eigenvalue `Λ`, `ℓ' > ℓ` and `Λ' > 0`, then the overlap `‖e i₀‖²` of `e` with the spike is therefore
at most `ℓ' (Λ' - Λ) / ((ℓ' - ℓ) Λ')`. -/
theorem mul_re_star_dotProduct_sampleCovariance_spikedData_mulVec_le [Fintype n] (i₀ : p)
    {ℓ ℓ' : ℝ} (hℓ : 0 ≤ ℓ) (hℓ' : 0 ≤ ℓ') (X : Matrix p n 𝕜) (e : p → 𝕜) :
    ℓ' * RCLike.re (star e ⬝ᵥ sampleCovariance (spikedData i₀ ℓ X) *ᵥ e) ≤
      (⨆ i, (isHermitian_sampleCovariance (spikedData i₀ ℓ' X)).eigenvalues i) *
        (ℓ' * RCLike.re (star e ⬝ᵥ e) - (ℓ' - ℓ) * ‖e i₀‖ ^ 2) := by
  have : Nonempty p := ⟨i₀⟩
  -- Test `S'` on `D e`, where the diagonal matrix `D` satisfies `D T'^{1/2} = √ℓ' T^{1/2}`.
  let w : p → ℝ := fun i ↦ if i = i₀ then √ℓ else √ℓ'
  let D : Matrix p p 𝕜 := diagonal fun i ↦ (w i : 𝕜)
  have hD : D * spikedData i₀ ℓ' X = √ℓ' • spikedData i₀ ℓ X := by
    ext i j
    rw [diagonal_mul, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [w, ↓reduceIte, spikedData_apply_self, mul_left_comm]
    · simp only [w, hi, ↓reduceIte, spikedData_apply_of_ne hi]
  have hw (i : p) : ‖(Dᴴ *ᵥ e) i‖ ^ 2 = (ℓ' - if i = i₀ then ℓ' - ℓ else 0) * ‖e i‖ ^ 2 := by
    rw [diagonal_conjTranspose, mulVec_diagonal, Pi.star_apply, norm_mul, norm_star,
      RCLike.norm_ofReal, mul_pow, sq_abs]
    rcases eq_or_ne i i₀ with rfl | hi
    · simp only [w, ↓reduceIte, Real.sq_sqrt hℓ, sub_sub_cancel]
    · simp only [w, hi, ↓reduceIte, Real.sq_sqrt hℓ', sub_zero]
  have hnorm : RCLike.re (star (Dᴴ *ᵥ e) ⬝ᵥ Dᴴ *ᵥ e) =
      ℓ' * RCLike.re (star e ⬝ᵥ e) - (ℓ' - ℓ) * ‖e i₀‖ ^ 2 := by
    simp only [← ofReal_sum_norm_sq_eq_dotProduct_star_self, RCLike.ofReal_re, hw, sub_mul, ite_mul,
      zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum]
  have hS : D * sampleCovariance (spikedData i₀ ℓ' X) * Dᴴ =
      ℓ' • sampleCovariance (spikedData i₀ ℓ X) := by
    rw [← sampleCovariance_mul, hD, sampleCovariance_real_smul, Real.sq_sqrt hℓ']
  have hform := star_dotProduct_conjTranspose_mul_mul_mulVec Dᴴ
    (sampleCovariance (spikedData i₀ ℓ' X)) Dᴴ e e
  simp only [conjTranspose_conjTranspose, hS, smul_mulVec, dotProduct_smul] at hform
  have hS' := isHermitian_sampleCovariance (spikedData i₀ ℓ' X)
  have h := (hS'.re_star_dotProduct_mulVec_mem_Icc (Dᴴ *ᵥ e)).2
  rwa [← hform, hnorm, RCLike.smul_re, ← hS'.iSup_eigenvalues_eq_eigenvalues₀] at h

end SpikedData

/-! ### Companions and spectral projectors -/

/-- **The companion of a data matrix with several spiked rows.** Let the rows of `X` be split into
those indexed by `r` and those indexed by `s`, and let `τ = 1` on the latter. Then the companion of
`T^{1/2} X`, `T = diagonal τ`, is that of the rows in `s` plus `X_rᴴ T_r⁺ X_r / N`, where `X_r`
consists of the rows in `r`, `T_r⁺` is diagonal with entries `max τ 0`, and `N` is the number of
columns. -/
theorem sampleCovarianceCompanion_diagonal_sqrt_mul [Fintype p] [DecidableEq p] [Fintype n]
    {r s : Type*} [Fintype r] [DecidableEq r] [Fintype s] (X : Matrix p n 𝕜) {τ : p → ℝ}
    (e : r ⊕ s ≃ p) (hτ : ∀ k, τ (e (.inr k)) = 1) :
    sampleCovarianceCompanion (diagonal (fun i ↦ ((√(τ i) : ℝ) : 𝕜)) * X) =
      sampleCovarianceCompanion (X.submatrix (e ∘ Sum.inr) id) +
        (1 / (Fintype.card n : ℝ)) • ((X.submatrix (e ∘ Sum.inl) id)ᴴ *
          diagonal (fun i ↦ ((max (τ (e (.inl i))) 0 : ℝ) : 𝕜)) *
            X.submatrix (e ∘ Sum.inl) id) := by
  have hentry (i : p) (a b : n) : star (((√(τ i) : ℝ) : 𝕜) * X i a) * (((√(τ i) : ℝ) : 𝕜) * X i b) =
      star (X i a) * ((max (τ i) 0 : ℝ) : 𝕜) * X i b := by
    rw [← Real.sq_sqrt', star_mul', RCLike.star_def, RCLike.conj_ofReal]
    push_cast
    ring
  rw [sampleCovarianceCompanion_def, sampleCovarianceCompanion_def, ← smul_add]
  congr 1
  ext a b
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [conjTranspose_apply, diagonal_mul, mul_diagonal, submatrix_apply, Function.comp_apply,
    id_eq, hentry]
  rw [← e.sum_comp, Fintype.sum_sum_type, add_comm]
  simp [hτ]

/-- **The functional calculus of a sample covariance with several spiked rows.** Let `S` and `C` be
the sample covariance of `T^{1/2} X`, `T = diagonal τ`, and its companion. For every `g : ℝ → ℝ`,
the entries of the function `x ↦ g x * x` of `S` are those of `X g(C) Xᴴ / N` times `√τᵢ √τⱼ`. -/
theorem cfc_mul_id_sampleCovariance_diagonal_sqrt_mul_apply [Fintype p] [DecidableEq p]
    [Fintype n] [DecidableEq n] (τ : p → ℝ) (X : Matrix p n 𝕜) (g : ℝ → ℝ) (i j : p) :
    cfc (fun x ↦ g x * x) (sampleCovariance (diagonal (fun i ↦ ((√(τ i) : ℝ) : 𝕜)) * X)) i j =
      ((√(τ i) * √(τ j) : ℝ) : 𝕜) * ((1 / (Fintype.card n : ℝ)) • (X * cfc g
        (sampleCovarianceCompanion (diagonal (fun i ↦ ((√(τ i) : ℝ) : 𝕜)) * X)) * Xᴴ)) i j := by
  set D : Matrix p p 𝕜 := diagonal fun i ↦ ((√(τ i) : ℝ) : 𝕜) with hD
  have hDh : Dᴴ = D := by simp [hD, diagonal_conjTranspose, Pi.star_def]
  have hmat (M : Matrix n n 𝕜) : D * X * M * (D * X)ᴴ = D * (X * M * Xᴴ) * D := by
    simp only [conjTranspose_mul, hDh, Matrix.mul_assoc]
  rw [cfc_mul_id_sampleCovariance, hmat]
  simp only [hD, Matrix.smul_apply, mul_diagonal, diagonal_mul, RCLike.real_smul_eq_coe_mul,
    RCLike.ofReal_mul]
  ring

end Matrix
