/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import TauCeti.Analysis.Matrix.LDL

/-!
# The pencil of a Hermitian and a positive definite matrix

Let `A` be Hermitian and `M` positive definite, as for a linear system `A x = b` with the
preconditioner `M`. The preconditioned operator `M⁻¹ A` is self-adjoint for the inner product
`⟨x, y⟩_M = y* M x`, because `M (M⁻¹ A) = A`; it is positive for this inner product when `A` is
positive definite. Its eigenvalues bound the pencil `A - γ M` in the Loewner order: `γ M ≤ A`
exactly when `γ` is at most every eigenvalue of `M⁻¹ A`, and `A ≤ γ M` exactly when `γ` is at
least every eigenvalue. The proof writes `Pᴴ M P = 1` with an invertible `P`; then
`Pᴴ (A - γ M) P = Pᴴ A P - γ`, and `M⁻¹ A = P (Pᴴ A P) P⁻¹` is similar to the Hermitian matrix
`Pᴴ A P`.

## Main results

* `Matrix.IsHermitian.inv_mul_isSelfAdjoint_inner`: `M⁻¹ A` is self-adjoint for `⟨·, ·⟩_M`, and
  positive when `A` is positive definite.
* `Matrix.IsHermitian.posSemidef_sub_smul_iff`: the Loewner bounds `γ M ≤ A` and `A ≤ γ M` in
  terms of the spectrum of `M⁻¹ A`.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §9.2.1, p. 277.
* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Springer,
  2016, (10.23) and Theorem 10.17, p. 242.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A M : Matrix ι ι 𝕜}

/-- **The preconditioned operator.** For Hermitian `A` and an invertible Hermitian `M`, the
operator `M⁻¹ A` is self-adjoint for the form `⟨x, y⟩_M = y* M x`, and it is positive for this
form when `A` is positive definite: `y* M (M⁻¹ A x) = y* A x`. -/
theorem IsHermitian.inv_mul_isSelfAdjoint_inner (hA : A.IsHermitian) (hM : M.IsHermitian)
    (hMu : IsUnit M) :
    (∀ x y : ι → 𝕜, star y ⬝ᵥ (M *ᵥ ((M⁻¹ * A) *ᵥ x)) = star ((M⁻¹ * A) *ᵥ y) ⬝ᵥ (M *ᵥ x)) ∧
      (A.PosDef → ∀ x : ι → 𝕜, x ≠ 0 → 0 < RCLike.re (star x ⬝ᵥ (M *ᵥ ((M⁻¹ * A) *ᵥ x)))) := by
  have hMd : IsUnit M.det := (isUnit_iff_isUnit_det M).1 hMu
  have hMM : M * (M⁻¹ * A) = A := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hMd, Matrix.one_mul]
  have hBM : (M⁻¹ * A)ᴴ * M = A := by
    rw [conjTranspose_mul, conjTranspose_nonsing_inv, hA.eq, hM.eq, Matrix.mul_assoc,
      nonsing_inv_mul _ hMd, Matrix.mul_one]
  refine ⟨fun x y ↦ ?_, fun hApos x hx ↦ ?_⟩
  · rw [mulVec_mulVec, hMM, star_mulVec, dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul,
      hBM]
  · rw [mulVec_mulVec, hMM]
    exact (RCLike.pos_iff.1 (hApos.dotProduct_mulVec_pos hx)).1

/-- **The spectral constants of a pencil.** For Hermitian `A` and positive definite `M`,
`γ M ≤ A` in the Loewner order exactly when `γ` is at most every eigenvalue of `M⁻¹ A`, and
`A ≤ γ M` exactly when `γ` is at least every eigenvalue of `M⁻¹ A`. -/
theorem IsHermitian.posSemidef_sub_smul_iff (hA : A.IsHermitian) (hM : M.PosDef) (γ : ℝ) :
    ((A - γ • M).PosSemidef ↔ ∀ μ ∈ spectrum 𝕜 (M⁻¹ * A), (γ : 𝕜) ≤ μ) ∧
      ((γ • M - A).PosSemidef ↔ ∀ μ ∈ spectrum 𝕜 (M⁻¹ * A), μ ≤ (γ : 𝕜)) := by
  obtain ⟨P, hP⟩ : ∃ P : Matrix ι ι 𝕜, Pᴴ * M * P = 1 := by
    -- an auxiliary linear order on `ι`, for a triangular factor; the identity does not see it
    let _ : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
    obtain ⟨P, -, hP⟩ := hM.exists_isUpperTriangular_conjTranspose_mul_mul_eq_one
    exact ⟨P, by convert hP⟩
  have hPM : M * (P * Pᴴ) = 1 := by
    rw [← Matrix.mul_assoc]
    exact mul_eq_one_comm.1 (by rw [← Matrix.mul_assoc]; exact hP)
  have hPu : IsUnit P := (isUnit_iff_isUnit_det P).2 (isUnit_det_of_left_inverse hP)
  suffices h : ∀ B : Matrix ι ι 𝕜, B.IsHermitian → ∀ c : ℝ,
      ((B - c • M).PosSemidef ↔ ∀ μ ∈ spectrum 𝕜 (M⁻¹ * B), (c : 𝕜) ≤ μ) by
    refine ⟨h A hA γ, ?_⟩
    have := h (-A) hA.neg (-γ)
    rw [neg_smul, sub_neg_eq_add, neg_add_eq_sub, Matrix.mul_neg, ← spectrum.neg_eq,
      RCLike.ofReal_neg] at this
    rw [this]
    refine ⟨fun h μ hμ ↦ neg_le_neg_iff.1 (h (-μ) (by simpa using hμ)),
      fun h μ hμ ↦ neg_le.2 (h (-μ) hμ)⟩
  intro B hB c
  -- congruence by `P` turns the pencil into the Hermitian matrix `Pᴴ * B * P`
  have hcong : Pᴴ * (B - c • M) * P = Pᴴ * B * P - c • 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hP]
  have hspec : spectrum 𝕜 (M⁻¹ * B) = spectrum 𝕜 (Pᴴ * B * P) := by
    have hu : (↑hPu.unit⁻¹ : Matrix ι ι 𝕜) * P = 1 := hPu.val_inv_mul
    rw [Matrix.inv_eq_right_inv hPM, ← spectrum.units_conjugate' (u := hPu.unit),
      IsUnit.unit_spec, Matrix.mul_assoc P, ← Matrix.mul_assoc _ P, hu, Matrix.one_mul]
  have hherm : (Pᴴ * B * P - algebraMap 𝕜 (Matrix ι ι 𝕜) c).IsHermitian := by
    rw [Algebra.algebraMap_eq_smul_one, ← RCLike.real_smul_eq_coe_smul, ← hcong]
    exact isHermitian_conjTranspose_mul_mul P
      (hB.sub (hM.isHermitian.smul (IsSelfAdjoint.all c)))
  rw [← Matrix.IsUnit.posSemidef_star_left_conjugate_iff hPu, star_eq_conjTranspose, hcong, hspec,
    posSemidef_iff_isHermitian_and_spectrum_nonneg, RCLike.real_smul_eq_coe_smul (K := 𝕜),
    ← Algebra.algebraMap_eq_smul_one, ← spectrum.sub_singleton_eq, and_iff_right hherm]
  simp [Set.subset_def, sub_nonneg]

end Matrix
