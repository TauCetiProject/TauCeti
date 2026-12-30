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
`C = Xᴴ X / N` satisfy `S X = X C`. This transports the functional calculus of `C` to that of `S`:
the spectral projector of `S` on a set `Ω` of nonzero reals is `X g(C) Xᴴ / N`, where `g(x) = x⁻¹`
on `Ω` and `g = 0` elsewhere.

Together with `Matrix.eigenvalues₀_sampleCovariance_eq_dite`, this reduces statements about a
covariance matrix with finitely many unusual rows to statements about a finite-rank perturbation of
the companion of the other rows, whose size does not depend on the number of rows.

## Main definitions and results

* `Matrix.sampleCovarianceCompanion`: the companion `Xᴴ X / N` of the sample covariance of a data
  matrix `X` with `N` columns.
* `Matrix.posSemidef_sampleCovarianceCompanion`: the companion is positive semidefinite.
* `Matrix.cfc_indicator_sampleCovariance`: the spectral projector of the sample covariance on a set
  of nonzero reals in terms of the functional calculus of its companion.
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
    sampleCovarianceCompanion X j k =
      (1 / (Fintype.card n : ℝ)) • ∑ i, star (X i j) * X i k := by
  simp only [sampleCovarianceCompanion_def, Matrix.smul_apply, Matrix.mul_apply,
    conjTranspose_apply]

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

variable [DecidableEq m] [DecidableEq n]

/-- **The spectral projector of a sample covariance in terms of its companion.** If `0 ∉ Ω`, then
the spectral projector of `X Xᴴ / N` on `Ω` is `X g(Xᴴ X / N) Xᴴ / N`, where `g(x) = x⁻¹` on `Ω`
and `g = 0` outside `Ω`. -/
theorem cfc_indicator_sampleCovariance (X : Matrix m n 𝕜) {Ω : Set ℝ} (hΩ : 0 ∉ Ω) :
    cfc (Ω.indicator 1) (sampleCovariance X) = (1 / (Fintype.card n : ℝ)) •
      (X * cfc (Ω.indicator (·⁻¹)) (sampleCovarianceCompanion X) * Xᴴ) := by
  have hS := isHermitian_sampleCovariance X
  have hSX : sampleCovariance X * X = X * sampleCovarianceCompanion X := by
    rw [sampleCovariance_def, sampleCovarianceCompanion_def, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have hf : (Ω.indicator 1 : ℝ → ℝ) = fun x ↦ Ω.indicator (·⁻¹) x * x := by
    funext x
    by_cases hx : x ∈ Ω
    · simp [hx, ne_of_mem_of_not_mem hx hΩ]
    · simp [hx]
  rw [hf, ← hS.cfc_mul, ← hS.cfc_mul_eq_mul_cfc (isHermitian_sampleCovarianceCompanion X) hSX,
    sampleCovariance_def X, Matrix.mul_smul, Matrix.mul_assoc]

end Matrix
