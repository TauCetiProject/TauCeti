/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Exponential.Spectrum

/-!
# Frobenius bounds for Hermitian matrix exponentials

The distance from `exp X` to the identity is controlled by its distance to `exp (-X)`.
For a Hermitian Cartan parameter the latter difference is twice the part of the exponential
that exchanges the two sign spaces of the defining involution.
-/

public section

open scoped Matrix.Norms.Frobenius

namespace Matrix.IsHermitian

/-- In Frobenius norm, the exponential of a Hermitian matrix is at least as close to the
identity as it is to its inverse. -/
theorem frobenius_norm_exp_sub_one_le_norm_exp_sub_exp_neg
    {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {X : Matrix n n 𝕜} (hX : X.IsHermitian) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖NormedSpace.exp X - NormedSpace.exp (-X)‖ := by
  let U := hX.eigenvectorUnitary
  have h₁ : star (U : Matrix n n 𝕜) * NormedSpace.exp X * U =
      diagonal (fun i ↦ (Real.exp (hX.eigenvalues i) : 𝕜)) := by
    simpa only [one_smul, one_mul] using
      hX.star_eigenvectorUnitary_mul_exp_smul_mul_eigenvectorUnitary 1
  have h₂ : star (U : Matrix n n 𝕜) * NormedSpace.exp (-X) * U =
      diagonal (fun i ↦ (Real.exp (-hX.eigenvalues i) : 𝕜)) := by
    simpa only [neg_smul, one_smul, neg_mul, one_mul] using
      hX.star_eigenvectorUnitary_mul_exp_smul_mul_eigenvectorUnitary (-1)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← frobenius_norm_sq_conj_unitary U (NormedSpace.exp X - 1) U.property,
    ← frobenius_norm_sq_conj_unitary U (NormedSpace.exp X - NormedSpace.exp (-X)) U.property]
  simp only [← star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, h₁, h₂, Matrix.mul_one,
    UnitaryGroup.star_mul_self, frobenius_norm_sq_eq_sum_norm_sq]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  simp only [Matrix.sub_apply]
  by_cases hij : i = j
  · subst j
    simp only [diagonal_apply_eq, one_apply_eq]
    rw [← RCLike.ofReal_one (K := 𝕜)]
    simp only [← RCLike.ofReal_sub, RCLike.norm_ofReal, Real.exp_neg]
    -- On each positive eigenvalue `a` of the exponential, `a - a⁻¹ = (a - 1)(1 + a⁻¹)`.
    let a := Real.exp (hX.eigenvalues i)
    have ha : 0 < a := Real.exp_pos _
    have hfactor : a - a⁻¹ = (a - 1) * (1 + a⁻¹) := by
      field_simp
      ring
    rw [hfactor, abs_mul]
    have hbound : 1 ≤ |1 + a⁻¹| :=
      (le_add_of_nonneg_right (inv_nonneg.mpr ha.le)).trans (le_abs_self _)
    exact pow_le_pow_left₀ (abs_nonneg _) (le_mul_of_one_le_right (abs_nonneg _) hbound) 2
  · simp [diagonal_apply_ne _ hij, one_apply_ne hij]

end Matrix.IsHermitian
