/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SampleSecondMoment

/-!
# Companions of sample covariances and of their spikes

The sample covariance `X Xᴴ / n` of a `p × n` data matrix `X` and its companion `Xᴴ X / n` have
the same nonzero eigenvalues, and a unit eigenvector `e` of the first for an eigenvalue `μ > 0`
gives the unit eigenvector `f = Xᴴ e / √(n μ)` of the second, with `X f = √(n μ) e`. In particular
the coordinates of `e` are, up to the factor `√(n μ)`, the products of the rows of `X` with `f`.

The companion is a sum over the rows of the data matrix, so it separates the rows. If the row `0`
of `X` is multiplied by `√ℓ`, that is, if `X` is replaced by `T^{1/2} X` with
`T = diag(ℓ, 1, …, 1)`, then the companion is the companion of the other rows plus `ℓ u uᴴ`, where
`uᴴ` is the row `0` of `X` divided by `√n`. A spike in the population covariance is therefore an
additive rank-one perturbation of the companion.

## Main results

* `Matrix.exists_companion_eigenvector_of_sampleCovariance_mulVec_eq_smul`: the eigenvector of the
  companion attached to an eigenvector of the sample covariance.
* `Matrix.spikedData`: the data matrix `T^{1/2} X` of a population with one spike, and
  `Matrix.sampleCovariance_spikedData`: its sample covariance is `T^{1/2} (X Xᴴ / n) T^{1/2}`.
* `Matrix.conjTranspose_mul_self_spikedData_zero`: the rank-one decomposition of the companion of a
  spiked data matrix.

## References

* J. Yao, S. Zheng, Z. Bai, *Large Sample Covariance Matrices and High-Dimensional Data Analysis*,
  Cambridge University Press, 2015, §11.2.
-/

public section

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]

/-! ### Eigenvectors of the companion -/

/-- **Companion eigenvectors.** If `e` is a unit eigenvector of the sample covariance `X Xᴴ / n` for
an eigenvalue `μ > 0`, then the companion `Xᴴ X / n` has a unit eigenvector `f` for `μ` with
`X f = √(n μ) e`, namely `f = Xᴴ e / √(n μ)`. -/
theorem exists_companion_eigenvector_of_sampleCovariance_mulVec_eq_smul {p : Type*} [Fintype p]
    (X : Matrix p n 𝕜) {e : p → 𝕜} {μ : ℝ} (hμ : 0 < μ)
    (he : sampleCovariance X *ᵥ e = (μ : 𝕜) • e) (he₁ : star e ⬝ᵥ e = 1) :
    ∃ f : n → 𝕜, ((1 / (Fintype.card n : ℝ)) • (Xᴴ * X)) *ᵥ f = (μ : 𝕜) • f ∧
      star f ⬝ᵥ f = 1 ∧ X *ᵥ f = ((√(Fintype.card n * μ) : ℝ) : 𝕜) • e := by
  have hμ0 : (μ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hμ.ne'
  -- The sample is nonempty, since otherwise the covariance vanishes.
  have hn : 0 < (Fintype.card n : ℝ) := by
    rcases isEmpty_or_nonempty n with hn | hn
    · have he0 : e = 0 := by
        have h : (μ : 𝕜) • e = 0 := by rw [← he, sampleCovariance_def]; simp
        exact (smul_eq_zero.1 h).resolve_left hμ0
      simp [he0] at he₁
    · exact_mod_cast Fintype.card_pos
  have hXX : X *ᵥ (Xᴴ *ᵥ e) = ((Fintype.card n * μ : ℝ) : 𝕜) • e := by
    rw [sampleCovariance_def, smul_mulVec, RCLike.real_smul_eq_coe_smul (K := 𝕜)] at he
    rw [mulVec_mulVec, RCLike.ofReal_mul, mul_smul, ← he, smul_smul, ← RCLike.ofReal_mul,
      mul_one_div_cancel hn.ne', RCLike.ofReal_one, one_smul]
  set r : ℝ := √(Fintype.card n * μ)
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r * r = Fintype.card n * μ := Real.mul_self_sqrt (by positivity)
  have hr' : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hr0.ne'
  have hXf : X *ᵥ (((r⁻¹ : ℝ) : 𝕜) • (Xᴴ *ᵥ e)) = (r : 𝕜) • e := by
    rw [mulVec_smul, hXX, smul_smul, ← RCLike.ofReal_mul, ← hr2, inv_mul_cancel_left₀ hr0.ne']
  refine ⟨((r⁻¹ : ℝ) : 𝕜) • (Xᴴ *ᵥ e), ?_, ?_, hXf⟩
  · rw [smul_mulVec, ← mulVec_mulVec, hXf, mulVec_smul, smul_smul,
      RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
    congr 2
    field_simp
    rw [sq, hr2]
  · rw [star_smul, smul_dotProduct, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
      hXf, dotProduct_smul, he₁]
    simp [hr']

/-! ### Spiked data matrices -/

section SpikedData

variable {p : Type*} [DecidableEq p] [Fintype p]

/-- The data matrix `T^{1/2} X` for the spiked population covariance `T = diag(1, …, ℓ, …, 1)` with
the entry `ℓ ≥ 0` in position `i₀`; that is, the data matrix `X` with its row `i₀` multiplied by
`√ℓ`. For `ℓ < 0`, where `√ℓ = 0`, it is the data matrix for the spike `0`. -/
noncomputable def spikedData (i₀ : p) (ℓ : ℝ) (X : Matrix p n 𝕜) : Matrix p n 𝕜 :=
  diagonal (fun i ↦ ((√((Pi.mulSingle i₀ ℓ : p → ℝ) i) : ℝ) : 𝕜)) * X

omit [Fintype n] in
/-- The defining formula of `spikedData`. -/
theorem spikedData_def (i₀ : p) (ℓ : ℝ) (X : Matrix p n 𝕜) :
    spikedData i₀ ℓ X = diagonal (fun i ↦ ((√((Pi.mulSingle i₀ ℓ : p → ℝ) i) : ℝ) : 𝕜)) * X :=
  (rfl)

omit [Fintype n] in
/-- The entries of the spiked row are multiplied by `√ℓ`. -/
@[simp]
theorem spikedData_apply_self (i₀ : p) (ℓ : ℝ) (X : Matrix p n 𝕜) (j : n) :
    spikedData i₀ ℓ X i₀ j = ((√ℓ : ℝ) : 𝕜) * X i₀ j := by
  rw [spikedData_def, diagonal_mul, Pi.mulSingle_eq_same]

omit [Fintype n] in
/-- The rows other than the spiked one are unchanged. -/
theorem spikedData_apply_of_ne {i₀ i : p} (hi : i ≠ i₀) (ℓ : ℝ) (X : Matrix p n 𝕜) (j : n) :
    spikedData i₀ ℓ X i j = X i j := by
  rw [spikedData_def, diagonal_mul, Pi.mulSingle_eq_of_ne hi, Real.sqrt_one, RCLike.ofReal_one,
    one_mul]

omit [Fintype n] in
/-- A negative spike acts as the spike `0`, since `√ℓ = 0` for `ℓ ≤ 0`. -/
theorem spikedData_of_nonpos (i₀ : p) {ℓ : ℝ} (hℓ : ℓ ≤ 0) (X : Matrix p n 𝕜) :
    spikedData i₀ ℓ X = spikedData i₀ 0 X := by
  ext i j
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [spikedData_apply_self, spikedData_apply_self, Real.sqrt_eq_zero_of_nonpos hℓ,
      Real.sqrt_zero]
  · rw [spikedData_apply_of_ne hi, spikedData_apply_of_ne hi]

omit [Fintype n] in
/-- A real star-algebra homomorphism commutes with the spiking of a data matrix. -/
theorem spikedData_map {𝕜' : Type*} [RCLike 𝕜'] (i₀ : p) (ℓ : ℝ) (X : Matrix p n 𝕜)
    (f : 𝕜 →⋆ₐ[ℝ] 𝕜') : spikedData i₀ ℓ (X.map f) = (spikedData i₀ ℓ X).map f := by
  have hf : f ((√ℓ : ℝ) : 𝕜) = ((√ℓ : ℝ) : 𝕜') := f.toAlgHom.commutes √ℓ
  ext i j
  rcases eq_or_ne i i₀ with rfl | hi
  · rw [spikedData_apply_self, map_apply, map_apply, spikedData_apply_self, map_mul, hf]
  · rw [spikedData_apply_of_ne hi, map_apply, map_apply, spikedData_apply_of_ne hi]

/-- The sample covariance of a spiked data matrix is `T^{1/2} (X Xᴴ / n) T^{1/2}`. -/
theorem sampleCovariance_spikedData (i₀ : p) (ℓ : ℝ) (X : Matrix p n 𝕜) :
    sampleCovariance (spikedData i₀ ℓ X) =
      diagonal (fun i ↦ ((√((Pi.mulSingle i₀ ℓ : p → ℝ) i) : ℝ) : 𝕜)) * sampleCovariance X *
        diagonal (fun i ↦ ((√((Pi.mulSingle i₀ ℓ : p → ℝ) i) : ℝ) : 𝕜)) := by
  have hstar : star (fun i ↦ ((√((Pi.mulSingle i₀ ℓ : p → ℝ) i) : ℝ) : 𝕜)) =
      fun i ↦ ((√((Pi.mulSingle i₀ ℓ : p → ℝ) i) : ℝ) : 𝕜) := by
    funext i
    simp
  rw [sampleCovariance_def, sampleCovariance_def, spikedData_def, conjTranspose_mul,
    diagonal_conjTranspose, hstar, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

end SpikedData

omit [Fintype n] in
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
