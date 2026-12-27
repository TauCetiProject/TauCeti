/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import TauCeti.Analysis.Matrix.SampleSecondMoment
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.SampleCovariance.Eigenvalues

/-!
# Spectral data of a sample covariance matrix and of its companion

The sample covariance `S = X Xᴴ / N` of a data matrix `X` with `N` columns and its companion
`C = Xᴴ X / N` have the same nonzero eigenvalues. Their ordered eigenvalues agree index by index as
long as the index is smaller than both sizes, and `S X = X C` transports the functional calculus of
`C` to that of `S`: the spectral projector of `S` on a set `Ω` of nonzero reals is
`X g(C) Xᴴ / N`, where `g(x) = x⁻¹` on `Ω` and `g = 0` elsewhere.

These identities reduce statements about a covariance matrix with finitely many unusual rows to
statements about a finite-rank perturbation of the companion of the other rows.

## Main results

* `Matrix.eigenvalues₀_sampleCovariance_eq_dite`: the ordered eigenvalues of the sample covariance
  in terms of those of its companion.
* `Matrix.card_lt_eigenvalues₀_sampleCovariance_le`: the sample covariance has at most as many
  eigenvalues above a nonnegative level as its companion.
* `Matrix.cfc_indicator_sampleCovariance`: the spectral projector of the sample covariance on a set
  of nonzero reals in terms of the functional calculus of its companion.
-/

public section

open Finset

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [RCLike 𝕜]

omit [Fintype m] [DecidableEq m] [DecidableEq n] in
/-- The companion is the other Gram matrix of the data matrix divided by the square root of the
sample size. -/
private theorem companion_eq_conjTranspose_mul_self [Fintype m] (X : Matrix m n 𝕜) :
    (1 / (Fintype.card n : ℝ)) • (Xᴴ * X) =
      ((√(Fintype.card n : ℝ))⁻¹ • X)ᴴ * ((√(Fintype.card n : ℝ))⁻¹ • X) := by
  simp [conjTranspose_smul, smul_mul, Matrix.mul_smul, smul_smul, ← sq, inv_pow, Real.sq_sqrt]

/-- The `i`-th largest eigenvalue of the sample covariance `X Xᴴ / N` is the `i`-th largest
eigenvalue of its companion `Xᴴ X / N` if `i` is less than the sample size `N`, and `0`
otherwise. -/
theorem eigenvalues₀_sampleCovariance_eq_dite (X : Matrix m n 𝕜)
    (hC : ((1 / (Fintype.card n : ℝ)) • (Xᴴ * X)).IsHermitian) (i : Fin (Fintype.card m)) :
    (isHermitian_sampleCovariance X).eigenvalues₀ i =
      if hi : (i : ℕ) < Fintype.card n then hC.eigenvalues₀ ⟨i, hi⟩ else 0 := by
  rw [congrFun (IsHermitian.eigenvalues₀_congr
    (sampleCovariance_eq_mul_conjTranspose_self_inv_sqrt_smul X) (isHermitian_sampleCovariance X)
    (isHermitian_mul_conjTranspose_self _)) i, eigenvalues₀_mul_conjTranspose_self_eq_dite,
    IsHermitian.eigenvalues₀_congr (companion_eq_conjTranspose_mul_self X) hC
      (isHermitian_conjTranspose_mul_self _)]

/-- The sample covariance has at most as many eigenvalues above a nonnegative level as its
companion. -/
theorem card_lt_eigenvalues₀_sampleCovariance_le (X : Matrix m n 𝕜)
    (hC : ((1 / (Fintype.card n : ℝ)) • (Xᴴ * X)).IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    #{i | t < (isHermitian_sampleCovariance X).eigenvalues₀ i} ≤ #{j | t < hC.eigenvalues₀ j} := by
  rw [← card_map Fin.valEmbedding, ← card_map (s := {j | t < hC.eigenvalues₀ j}) Fin.valEmbedding]
  refine card_le_card fun k hk ↦ ?_
  obtain ⟨i, hi, rfl⟩ := mem_map.1 hk
  rw [mem_filter_univ, eigenvalues₀_sampleCovariance_eq_dite X hC] at hi
  split_ifs at hi with hin
  · exact mem_map.2 ⟨⟨i, hin⟩, mem_filter_univ _ |>.2 hi, rfl⟩
  · exact absurd hi ht.not_gt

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
    · have hx0 : x ≠ 0 := fun h ↦ hΩ (h ▸ hx)
      simp [hx, hx0]
    · simp [hx]
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ (sampleCovariance X)) :=
    Matrix.finite_real_spectrum.continuousOn f
  rw [hf, cfc_mul _ _ _ (hcont _) (hcont _), cfc_id' ℝ (sampleCovariance X) hS.isSelfAdjoint,
    ← hS.cfc_mul_eq_mul_cfc hC hSX, sampleCovariance_def X, Matrix.mul_smul, Matrix.mul_assoc]

end Matrix
