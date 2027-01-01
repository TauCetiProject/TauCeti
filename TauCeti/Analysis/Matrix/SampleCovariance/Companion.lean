/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import TauCeti.Analysis.Matrix.SampleSecondMoment
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# The companion of a sample covariance matrix

The sample covariance `S = X Xᴴ / N` of a data matrix `X` with `N` columns and its companion
`C = Xᴴ X / N` satisfy `S X = X C`. Hence the function `x ↦ g x * x` of `S` is `X g(C) Xᴴ / N`. If
`g(x) = x⁻¹` on a set `Ω` without `0` and `g = 0` elsewhere, this is the spectral projector on `Ω`.

Together with `Matrix.eigenvalues₀_sampleCovariance_eq_dite`, this reduces statements about a
covariance matrix with finitely many unusual rows to statements about a finite-rank perturbation of
the companion of the other rows, whose size does not depend on the number of rows.

## Main definitions and results

* `Matrix.sampleCovarianceCompanion`: the companion `C = Xᴴ X / N` of the sample covariance `S`.
* `Matrix.sampleCovarianceCompanion_eq_smul_sampleCovariance_conjTranspose`: the companion is the
  sample covariance of `Xᴴ`, rescaled by the number of rows over the number of columns of `X`.
* `Matrix.sampleCovarianceCompanion_map`, `Matrix.sampleCovarianceCompanion_smul`,
  `Matrix.sampleCovarianceCompanion_real_smul`: the companion under real star-algebra homomorphisms
  and under scaling of the data.
* `Matrix.posSemidef_sampleCovarianceCompanion`: the companion is positive semidefinite.
* `Matrix.sampleCovariance_mul_self_eq_mul_sampleCovarianceCompanion`: the identity `S X = X C`.
* `Matrix.exists_companion_eigenvector_of_sampleCovariance_mulVec_eq_smul`: a unit eigenvector `e`
  of `S` for an eigenvalue `μ ≠ 0` gives a unit eigenvector `f` of `C` with `X f = √(N μ) e`.
* `Matrix.cfc_mul_id_sampleCovariance`, `Matrix.cfc_indicator_sampleCovariance`: the functions
  `x ↦ g x * x` of `S` and its spectral projectors on sets of nonzero reals, in terms of `C`.
-/

public section

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜]

/-- The companion `Xᴴ X / N` of the sample covariance `X Xᴴ / N` of a data matrix `X` with `N`
columns. Its size does not depend on the number of rows. -/
noncomputable def sampleCovarianceCompanion (X : Matrix m n 𝕜) : Matrix n n 𝕜 :=
  (1 / (Fintype.card n : ℝ)) • (Xᴴ * X)

/-- The companion as a normalized Gram matrix. -/
theorem sampleCovarianceCompanion_def (X : Matrix m n 𝕜) :
    sampleCovarianceCompanion X = (1 / (Fintype.card n : ℝ)) • (Xᴴ * X) := (rfl)

/-- The entries of the companion. -/
@[simp]
theorem sampleCovarianceCompanion_apply (X : Matrix m n 𝕜) (j k : n) :
    sampleCovarianceCompanion X j k = (1 / (Fintype.card n : ℝ)) • ∑ i, star (X i j) * X i k := by
  simp only [sampleCovarianceCompanion_def, Matrix.smul_apply, Matrix.mul_apply,
    conjTranspose_apply]

/-- The companion `Xᴴ X / N` of the sample covariance of `X` is the sample covariance `Xᴴ X / M` of
`Xᴴ` times `M / N`, where `M` and `N` are the numbers of rows and columns of `X`. If one of them is
zero, then both sides vanish. -/
theorem sampleCovarianceCompanion_eq_smul_sampleCovariance_conjTranspose (X : Matrix m n 𝕜) :
    sampleCovarianceCompanion X =
      ((Fintype.card m : ℝ) / Fintype.card n) • sampleCovariance Xᴴ := by
  rw [sampleCovarianceCompanion_def, sampleCovariance_def, conjTranspose_conjTranspose, smul_smul]
  cases isEmpty_or_nonempty m
  · rw [Subsingleton.elim X 0, Matrix.mul_zero, smul_zero, smul_zero]
  · congr 1
    field_simp

/-- A real star-algebra homomorphism commutes with the companion of a sample covariance. -/
@[simp]
theorem sampleCovarianceCompanion_map {𝕜' : Type*} [RCLike 𝕜'] (X : Matrix m n 𝕜)
    (f : 𝕜 →⋆ₐ[ℝ] 𝕜') :
    sampleCovarianceCompanion (X.map f) = (sampleCovarianceCompanion X).map f := by
  ext j k
  simp only [sampleCovarianceCompanion_apply, map_apply, RCLike.real_smul_eq_coe_mul, map_mul,
    map_sum, map_star]
  congr 1
  simpa only [RCLike.algebraMap_eq_ofReal, StarAlgHom.coe_toAlgHom] using
    (f.toAlgHom.commutes (1 / (Fintype.card n : ℝ))).symm

/-- Scaling the data scales the companion by the scalar times its conjugate. -/
@[simp]
theorem sampleCovarianceCompanion_smul (X : Matrix m n 𝕜) (c : 𝕜) :
    sampleCovarianceCompanion (c • X) = (c * star c) • sampleCovarianceCompanion X := by
  simp only [sampleCovarianceCompanion_def, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_smul, smul_comm (1 / (Fintype.card n : ℝ)) (c * star c)]

/-- Multiplying all data by a real scalar multiplies the companion by its square. This includes zero
scalars and empty samples. -/
@[simp]
theorem sampleCovarianceCompanion_real_smul (X : Matrix m n 𝕜) (c : ℝ) :
    sampleCovarianceCompanion (c • X) = c ^ 2 • sampleCovarianceCompanion X := by
  rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), sampleCovarianceCompanion_smul]
  simp [sq, RCLike.real_smul_eq_coe_smul (K := 𝕜)]

open scoped ComplexOrder in
/-- The companion of a sample covariance is positive semidefinite. -/
theorem posSemidef_sampleCovarianceCompanion (X : Matrix m n 𝕜) :
    (sampleCovarianceCompanion X).PosSemidef := by
  rw [sampleCovarianceCompanion_def]
  exact (posSemidef_conjTranspose_mul_self X).smul (by positivity)

/-- The companion of a sample covariance is Hermitian. -/
theorem isHermitian_sampleCovarianceCompanion (X : Matrix m n 𝕜) :
    (sampleCovarianceCompanion X).IsHermitian := by
  rw [sampleCovarianceCompanion_def]
  exact (isHermitian_conjTranspose_mul_self X).smul (.all _)

/-- The data matrix intertwines the sample covariance `S` and its companion `C`: `S X = X C`. -/
theorem sampleCovariance_mul_self_eq_mul_sampleCovarianceCompanion (X : Matrix m n 𝕜) :
    sampleCovariance X * X = X * sampleCovarianceCompanion X := by
  rw [sampleCovariance_def, sampleCovarianceCompanion_def, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc]

open scoped ComplexOrder in
/-- **Companion eigenvectors.** If `e` is a unit eigenvector of the sample covariance of `X` for an
eigenvalue `μ ≠ 0`, then its companion has a unit eigenvector `f` for `μ` with `X f = √(N μ) e`,
where `N` is the number of columns, namely `f = Xᴴ e / √(N μ)`. Here `μ > 0`, since the sample
covariance is positive semidefinite. -/
theorem exists_companion_eigenvector_of_sampleCovariance_mulVec_eq_smul (X : Matrix m n 𝕜)
    {e : m → 𝕜} {μ : ℝ} (hμ₀ : μ ≠ 0) (he : sampleCovariance X *ᵥ e = (μ : 𝕜) • e)
    (he₁ : star e ⬝ᵥ e = 1) :
    ∃ f : n → 𝕜, sampleCovarianceCompanion X *ᵥ f = (μ : 𝕜) • f ∧
      star f ⬝ᵥ f = 1 ∧ X *ᵥ f = ((√(Fintype.card n * μ) : ℝ) : 𝕜) • e := by
  have hμ : 0 < μ := by
    have h := (posSemidef_sampleCovariance X).dotProduct_mulVec_nonneg e
    rw [he, dotProduct_smul, he₁, smul_eq_mul, mul_one, RCLike.ofReal_nonneg] at h
    exact h.lt_of_ne' hμ₀
  -- The sample is nonempty, since otherwise the covariance vanishes.
  have hn : (Fintype.card n : ℝ) ≠ 0 := fun hn ↦ by
    have he₀ : (μ : 𝕜) • e = 0 := by simp [← he, sampleCovariance_def, hn]
    simp [(smul_eq_zero.1 he₀).resolve_left (RCLike.ofReal_ne_zero.2 hμ.ne')] at he₁
  set r : ℝ := √(Fintype.card n * μ)
  have hr : r * r = Fintype.card n * μ := Real.mul_self_sqrt (by positivity)
  have hr₀ : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have hXe : X *ᵥ Xᴴ *ᵥ e = (r : 𝕜) • (r : 𝕜) • e := calc
    X *ᵥ Xᴴ *ᵥ e = (Fintype.card n : ℝ) • sampleCovariance X *ᵥ e := by
      simp only [sampleCovariance_def, smul_mulVec, mulVec_mulVec, one_div, smul_inv_smul₀ hn]
    _ = ((Fintype.card n * μ : ℝ) : 𝕜) • e := by
      rw [he, RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, ← RCLike.ofReal_mul]
    _ = (r : 𝕜) • (r : 𝕜) • e := by rw [← hr, RCLike.ofReal_mul, mul_smul]
  have hC := congrArg conjTranspose (sampleCovariance_mul_self_eq_mul_sampleCovarianceCompanion X)
  rw [conjTranspose_mul, conjTranspose_mul, (isHermitian_sampleCovariance X).eq,
    (isHermitian_sampleCovarianceCompanion X).eq] at hC
  refine ⟨(r : 𝕜)⁻¹ • Xᴴ *ᵥ e, ?_, ?_, ?_⟩
  · rw [mulVec_smul, mulVec_mulVec, ← hC, ← mulVec_mulVec, he, mulVec_smul, smul_comm]
  · rw [star_smul, star_mulVec, conjTranspose_conjTranspose, smul_dotProduct, dotProduct_smul,
      ← dotProduct_mulVec, hXe]
    simp only [star_inv₀, RCLike.star_def, RCLike.conj_ofReal, dotProduct_smul,
      inv_smul_smul₀ hr₀, he₁]
  · rw [mulVec_smul, hXe, inv_smul_smul₀ hr₀]

variable [DecidableEq m] [DecidableEq n]

/-- **The functional calculus of a sample covariance in terms of its companion.** For every
`g : ℝ → ℝ`, the function `x ↦ g x * x` of `X Xᴴ / N` is `X g(Xᴴ X / N) Xᴴ / N`. -/
theorem cfc_mul_id_sampleCovariance (X : Matrix m n 𝕜) (g : ℝ → ℝ) :
    cfc (fun x ↦ g x * x) (sampleCovariance X) =
      (1 / (Fintype.card n : ℝ)) • (X * cfc g (sampleCovarianceCompanion X) * Xᴴ) := by
  have hS := isHermitian_sampleCovariance X
  rw [← hS.cfc_mul, ← hS.cfc_mul_eq_mul_cfc (isHermitian_sampleCovarianceCompanion X)
    (sampleCovariance_mul_self_eq_mul_sampleCovarianceCompanion X), sampleCovariance_def X,
    Matrix.mul_smul, Matrix.mul_assoc]

/-- **The spectral projector of a sample covariance in terms of its companion.** If `0 ∉ Ω`, then
the projector on `Ω` is `X g(Xᴴ X / N) Xᴴ / N`, with `g(x) = x⁻¹` on `Ω` and `g = 0` elsewhere. -/
theorem cfc_indicator_sampleCovariance (X : Matrix m n 𝕜) {Ω : Set ℝ} (hΩ : 0 ∉ Ω) :
    cfc (Ω.indicator 1) (sampleCovariance X) = (1 / (Fintype.card n : ℝ)) •
      (X * cfc (Ω.indicator (·⁻¹)) (sampleCovarianceCompanion X) * Xᴴ) := by
  rw [← cfc_mul_id_sampleCovariance]
  congr 1
  funext x
  by_cases hx : x ∈ Ω
  · simp [hx, ne_of_mem_of_not_mem hx hΩ]
  · simp [hx]

end Matrix
