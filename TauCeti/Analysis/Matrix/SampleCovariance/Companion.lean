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
the companion of the other rows.

In limit theorems the data matrices are the corners of one infinite array. The file also defines the
companion of such a corner, whose size does not depend on the number of rows.

## Main definitions and results

* `TauCeti.sampleCovarianceCompanion`: the companion `Xᴴ X / n` of the top-left `r × n` corner `X`
  of an array.
* `TauCeti.posSemidef_sampleCovarianceCompanion`: this companion is positive semidefinite.
* `Matrix.cfc_indicator_sampleCovariance`: the spectral projector of the sample covariance on a set
  of nonzero reals in terms of the functional calculus of its companion.
-/

public section

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

/-- **The spectral projector of a sample covariance in terms of its companion.** If `0 ∉ Ω`, then
the spectral projector of `X Xᴴ / N` on `Ω` is `X g(Xᴴ X / N) Xᴴ / N`, where `g(x) = x⁻¹` on `Ω`
and `g = 0` outside `Ω`. -/
theorem cfc_indicator_sampleCovariance (X : Matrix m n 𝕜) {Ω : Set ℝ} (hΩ : 0 ∉ Ω) :
    cfc (Ω.indicator 1) (sampleCovariance X) = (1 / (Fintype.card n : ℝ)) •
      (X * cfc (Ω.indicator (·⁻¹)) ((1 / (Fintype.card n : ℝ)) • (Xᴴ * X)) * Xᴴ) := by
  have hS := isHermitian_sampleCovariance X
  have hC : ((1 / (Fintype.card n : ℝ)) • (Xᴴ * X)).IsHermitian :=
    (isHermitian_conjTranspose_mul_self X).smul (by simp [IsSelfAdjoint])
  have hSX : sampleCovariance X * X = X * ((1 / (Fintype.card n : ℝ)) • (Xᴴ * X)) := by
    rw [sampleCovariance_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hf : (Ω.indicator 1 : ℝ → ℝ) = fun x ↦ Ω.indicator (·⁻¹) x * x := by
    funext x
    by_cases hx : x ∈ Ω
    · simp [hx, ne_of_mem_of_not_mem hx hΩ]
    · simp [hx]
  rw [hf, ← hS.cfc_mul, ← hS.cfc_mul_eq_mul_cfc hC hSX, sampleCovariance_def X, Matrix.mul_smul,
    Matrix.mul_assoc]

end Matrix

namespace TauCeti

open Matrix
open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The companion `Xᴴ X / n` of the sample covariance `X Xᴴ / n` of the top-left `r × n` corner `X`
of the array `a`. Its size does not depend on the number `r` of rows. -/
noncomputable def sampleCovarianceCompanion (a : ℕ × ℕ → 𝕜) (r n : ℕ) : Matrix (Fin n) (Fin n) 𝕜 :=
  (1 / (n : ℝ)) • ((Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j))ᴴ *
    Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j))

/-- The companion as a normalized Gram matrix. -/
theorem sampleCovarianceCompanion_def (a : ℕ × ℕ → 𝕜) (r n : ℕ) : sampleCovarianceCompanion a r n =
    (1 / (n : ℝ)) • ((Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j))ᴴ *
      Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j)) := (rfl)

/-- The entries of the companion. -/
@[simp]
theorem sampleCovarianceCompanion_apply (a : ℕ × ℕ → 𝕜) (r n : ℕ) (j k : Fin n) :
    sampleCovarianceCompanion a r n j k =
      (1 / (n : ℝ)) • ∑ i : Fin r, star (a (i, j)) * a (i, k) := by
  simp only [sampleCovarianceCompanion_def, Matrix.smul_apply, Matrix.mul_apply,
    conjTranspose_apply, of_apply]

/-- The companion of a corner of an array is positive semidefinite. -/
theorem posSemidef_sampleCovarianceCompanion (a : ℕ × ℕ → 𝕜) (r n : ℕ) :
    (sampleCovarianceCompanion a r n).PosSemidef := by
  rw [sampleCovarianceCompanion_def]
  exact (posSemidef_conjTranspose_mul_self _).smul (by positivity)

/-- The companion of a corner of an array is Hermitian. -/
theorem isHermitian_sampleCovarianceCompanion (a : ℕ × ℕ → 𝕜) (r n : ℕ) :
    (sampleCovarianceCompanion a r n).IsHermitian :=
  (posSemidef_sampleCovarianceCompanion a r n).isHermitian

end TauCeti
