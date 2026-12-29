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
# Spectral projectors of a sample covariance matrix in terms of its companion

The sample covariance `S = X Xᴴ / N` of a data matrix `X` with `N` columns and its companion
`C = Xᴴ X / N` satisfy `S X = X C`. This transports the functional calculus of `C` to that of `S`:
the spectral projector of `S` on a set `Ω` of nonzero reals is `X g(C) Xᴴ / N`, where `g(x) = x⁻¹`
on `Ω` and `g = 0` elsewhere.

Together with `Matrix.eigenvalues₀_sampleCovariance_eq_dite`, this reduces statements about a
covariance matrix with finitely many unusual rows to statements about a finite-rank perturbation of
the companion of the other rows.

## Main results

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
