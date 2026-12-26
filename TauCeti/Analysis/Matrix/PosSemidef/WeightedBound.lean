/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Algebra.Ring.Semiconj

/-!
# Weighted bounds in the Loewner order

For a positive definite weight `W` and a Hermitian matrix `B`, the product of their
Euclidean operator norms bounds `B` from above in the order scaled by `W⁻¹`.
This transfers a spectral norm estimate to a bound on a weighted quadratic form.

For a positive definite `A`, a matrix `Z` with `A * Z` and `A * (1 - Z)` positive semidefinite is
self-adjoint for the energy inner product `⟪x, y⟫ = x* A y` and lies between `0` and `1` there. A
real polynomial bound `p ≤ ρ` on `[0, 1]` then gives `A * p(Z) ≤ ρ A`. This is how scalar
estimates on smoothing polynomials become energy-norm estimates for symmetric iterations
`Z = W⁻¹ * A` with `A ≤ W`.

## Main results

* `Matrix.PosDef.posSemidef_smul_inv_sub_of_norm_mul_le`: `B ≤ c W⁻¹` from `‖W‖ ‖B‖ ≤ c`.
* `Matrix.PosDef.posSemidef_smul_sub_mul_aeval`: `A * p(Z) ≤ ρ A` from `p ≤ ρ` on `[0, 1]`.
-/

public section

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- For positive definite `W` and Hermitian `B`, if `‖W‖ ‖B‖ ≤ c` in the Euclidean
operator norm, then `B ≤ c W⁻¹` in the Loewner order. -/
theorem PosDef.posSemidef_smul_inv_sub_of_norm_mul_le {W B : Matrix n n 𝕜}
    (hW : W.PosDef) (hB : B.IsHermitian) {c : ℝ} (hc : ‖W‖ * ‖B‖ ≤ c) :
    (c • W⁻¹ - B).PosSemidef := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  have hroot : ‖CFC.sqrt W‖ * ‖CFC.sqrt W‖ = ‖W‖ := by
    rw [CFC.norm_sqrt W hW.posSemidef.nonneg]
    exact Real.mul_self_sqrt (norm_nonneg W)
  have hnorm : ‖CFC.sqrt W * B * CFC.sqrt W‖ ≤ c := calc
    _ ≤ ‖CFC.sqrt W‖ * ‖B‖ * ‖CFC.sqrt W‖ := norm_mul₃_le
    _ = ‖W‖ * ‖B‖ := by rw [mul_right_comm, hroot]
    _ ≤ c := hc
  have hS := isHermitian_sqrt_mul_mul_sqrt W hB
  have hle : CFC.conjSqrt W B ≤ c • (1 : Matrix n n 𝕜) := by
    rw [CFC.conjSqrt_apply, Matrix.le_iff]
    exact (hS.posSemidef_smul_one_sub_iff c).2 fun i =>
      (Real.le_norm_self _).trans ((hS.norm_eigenvalues₀_le_l2_opNorm i).trans hnorm)
  have hWi := hW.isStrictlyPositive.ringInverse
  have h := CFC.conjSqrt_le_conjSqrt (c := Ring.inverse W) hle
  rw [CFC.conjSqrt_ringInverse_conjSqrt W B hW.isStrictlyPositive, map_smul,
    CFC.conjSqrt_one _ hWi.nonneg, ← Matrix.nonsing_inv_eq_ringInverse] at h
  exact Matrix.le_iff.mp h

/-- **A polynomial bound in the energy order.** Let `A` be positive definite and let `Z` be
self-adjoint for the inner product `⟪x, y⟫ = x* A y` with `0 ≤ Z ≤ 1` there, that is, `A * Z` and
`A * (1 - Z)` are positive semidefinite. If a real polynomial `p` is at most `ρ` on `[0, 1]`, then
`A * p(Z) ≤ ρ A` in the Loewner order. -/
theorem PosDef.posSemidef_smul_sub_mul_aeval {A Z : Matrix n n 𝕜} (hA : A.PosDef)
    (h0 : (A * Z).PosSemidef) (h1 : (A * (1 - Z)).PosSemidef) {p : Polynomial ℝ} {ρ : ℝ}
    (hp : ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x ≤ ρ) :
    (ρ • A - A * Polynomial.aeval Z p).PosSemidef := by
  -- Conjugating by `L = A^{1/2}` turns `Z` into the Hermitian matrix `Y = L Z L⁻¹`, `0 ≤ Y ≤ 1`.
  set L := CFC.sqrt A
  have hLL : L * L = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hdet : IsUnit L.det := hA.isUnit_det_sqrt
  have hLi : L⁻¹ * A * L⁻¹ = 1 := by
    rw [← hLL, nonsing_inv_mul_cancel_left _ _ hdet, Matrix.mul_nonsing_inv _ hdet]
  set Y := L * Z * L⁻¹
  have hY : L⁻¹ * (A * Z) * L⁻¹ = Y := by
    rw [← hLL]
    simp only [Y, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hdet]
  have hLh : L⁻¹ᴴ = L⁻¹ := (isHermitian_inv_sqrt A).eq
  have hY0 : Y.PosSemidef := by
    simpa only [hY, hLh] using h0.conjTranspose_mul_mul_same L⁻¹
  have hY1 : (1 - Y).PosSemidef := by
    have h := h1.conjTranspose_mul_mul_same L⁻¹
    simpa only [hLh, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hLi, hY] using h
  have hsemi : SemiconjBy L Z Y := by
    rw [SemiconjBy, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hsemip (q : Polynomial ℝ) : SemiconjBy L (Polynomial.aeval Z q) (Polynomial.aeval Y q) := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr => simpa only [map_add] using SemiconjBy.add_right hq hr
    | monomial k a =>
      simp only [Polynomial.aeval_monomial]
      exact SemiconjBy.mul_right (Algebra.commutes a L).symm (hsemi.pow_right k)
  -- `p(Y) ≤ ρ`, since the spectrum of `Y` lies in `[0, 1]`.
  have hYsa : IsSelfAdjoint Y := hY0.isHermitian
  have hspec : ∀ x ∈ spectrum ℝ Y, p.eval x ≤ ρ := by
    have hle : Y ≤ algebraMap ℝ (Matrix n n 𝕜) 1 := by
      rw [map_one, Matrix.le_iff]
      exact hY1
    intro x hx
    exact hp x ⟨spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hY0) hx,
      (le_algebraMap_iff_spectrum_le hYsa).1 hle x hx⟩
  have hpY : (ρ • (1 : Matrix n n 𝕜) - Polynomial.aeval Y p).PosSemidef := by
    rw [← cfc_polynomial p Y, ← Matrix.le_iff, ← Algebra.algebraMap_eq_smul_one]
    exact cfc_le_algebraMap _ ρ Y hspec
  convert PosSemidef.sqrt_mul_mul_sqrt A hpY using 1
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hLL,
    Matrix.mul_assoc, ← (hsemip p).eq, ← Matrix.mul_assoc, hLL]

end Matrix
