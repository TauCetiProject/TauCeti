/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.Analysis.Matrix.JacobiSOR
import TauCeti.Analysis.Matrix.DiscreteLyapunov

/-!
# The theorem of Ostrowski and Reich

Let `A` be a Hermitian positive definite matrix over `ℝ` or `ℂ` of size at least one, and `ω` a
real relaxation parameter. The successive over-relaxation (SOR) iterates `Matrix.sorIterate`
converge to the solution `A⁻¹ *ᵥ b` of `A *ᵥ x = b` for every right-hand side `b` and every
starting vector if and only if `0 < ω < 2`. The theorem is due to Reich for the Gauss–Seidel
iteration `ω = 1` and to Ostrowski in general.

Write `A = D + L + U` with `D` the diagonal, `L` the strictly lower and `U` the strictly upper
triangular part, `N = D + ω • L` and `B = N⁻¹ * A`, so that the SOR matrix is `G = 1 - ω • B`
(`Matrix.sorMatrix_eq_one_sub_smul_nonsing_inv_mul`). For Hermitian `A` and self-adjoint `ω`,
`U = Lᴴ` gives the identity

  `A - Gᴴ * A * G = (ω * (2 - ω)) • (Bᴴ * D * B)`.

For positive definite `A` and `0 < ω < 2` the right side is positive definite, so `G` strictly
decreases the energy form `x ↦ re (star x ⬝ᵥ A *ᵥ x)`, and its powers tend to zero by
`Matrix.isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul`. Conversely, if the powers
of `G` tend to zero then so do the powers of `det G = (1 - ω) ^ n`, which forces `‖1 - ω‖ < 1`
when `n ≥ 1`; this direction needs only nonzero diagonal entries.

## Main results

* `Matrix.sub_conjTranspose_sorMatrix_mul_mul_sorMatrix`: the identity
  `A - Gᴴ * A * G = (ω * (2 - ω)) • (Bᴴ * D * B)`.
* `Matrix.norm_one_sub_lt_one_of_isTopologicallyNilpotent_sorMatrix`: if the powers of the SOR
  matrix tend to zero, then `‖1 - ω‖ < 1`.
* `Matrix.isTopologicallyNilpotent_sorMatrix_iff`: for positive definite `A` of size at least one,
  the powers of the SOR matrix tend to zero if and only if `0 < ω < 2`.
* `Matrix.tendsto_sorIterate_of_posDef`: for positive definite `A` and `0 < ω < 2`, the SOR
  iterates tend to `A⁻¹ *ᵥ b`.
* `Matrix.forall_tendsto_sorIterate_iff`: the theorem of Ostrowski and Reich.

## References

* Yousef Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003:
  Theorem 4.10, p. 122, for the direction from `0 < ω < 2` to convergence.
* A. M. Ostrowski, *On the linear iteration procedures for symmetric matrices*, Rend. Mat. e
  Appl. (5) 14 (1954), 140–163.
* E. Reich, *On the convergence of the classical iterative method of solving linear simultaneous
  equations*, Ann. Math. Statistics 20 (1949), 448–451.
-/

public section

open Filter Topology
open scoped ComplexOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section StarRing

variable {R : Type*} [CommRing R] [StarRing R]

/-- The energy identity of the SOR iteration: for a Hermitian matrix `A` whose diagonal entries
are units and a self-adjoint relaxation parameter `ω`, the SOR matrix `G = sorMatrix A ω`
satisfies `A - Gᴴ * A * G = (ω * (2 - ω)) • (Bᴴ * D * B)`, where `D` and `L` are the diagonal
and the strictly lower triangular parts of `A` and `B = (D + ω • L)⁻¹ * A`. -/
theorem sub_conjTranspose_sorMatrix_mul_mul_sorMatrix {A : Matrix ι ι R} (hA : A.IsHermitian)
    (hAd : ∀ i, IsUnit (A i i)) {ω : R} (hω : IsSelfAdjoint ω) :
    A - (sorMatrix A ω)ᴴ * A * sorMatrix A ω =
      (ω * (2 - ω)) • (((diagonal A.diag + ω • strictLowerPart A)⁻¹ * A)ᴴ * diagonal A.diag *
        ((diagonal A.diag + ω • strictLowerPart A)⁻¹ * A)) := by
  rw [sorMatrix_eq_one_sub_smul_nonsing_inv_mul hAd]
  set N := diagonal A.diag + ω • strictLowerPart A
  set B := N⁻¹ * A
  have hNB : N * B = A :=
    mul_nonsing_inv_cancel_left _ _ (isUnit_det_diagonal_add_smul_strictLowerPart hAd ω)
  -- `Nᴴ = D + ω • U`, since `D` is self-adjoint and `Lᴴ = U` for Hermitian `A`.
  have hND : N + Nᴴ = 2 • diagonal A.diag + ω • (strictLowerPart A + strictUpperPart A) := by
    have hD : (diagonal A.diag)ᴴ = diagonal A.diag := by
      rw [diagonal_conjTranspose]
      exact congrArg diagonal (funext fun i ↦ hA.apply i i)
    simp only [N, conjTranspose_add, conjTranspose_smul, hω.star_eq, hD,
      conjTranspose_strictLowerPart, hA.eq]
    module
  have hA' : A = diagonal A.diag + (strictLowerPart A + strictUpperPart A) := by
    rw [← add_assoc, diagonal_diag_add_strictLowerPart_add_strictUpperPart]
  -- `Bᴴ * A = Bᴴ * N * B` and `A * B = Bᴴ * Nᴴ * B`, from `N * B = A` and `Aᴴ = A`.
  have hBA : ω • (Bᴴ * A) = ω • (Bᴴ * N * B) := by rw [Matrix.mul_assoc, hNB]
  have hAB : ω • (A * B) = ω • (Bᴴ * Nᴴ * B) := by
    conv_lhs => rw [← hA.eq, ← hNB, conjTranspose_mul]
  calc A - (1 - ω • B)ᴴ * A * (1 - ω • B)
      = ω • (A * B) + ω • (Bᴴ * A) - (ω * ω) • (Bᴴ * A * B) := by
        simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hω.star_eq,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.mul_assoc]
        module
    _ = Bᴴ * (ω • (N + Nᴴ) - (ω * ω) • A) * B := by
        rw [hAB, hBA]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
        module
    _ = (ω * (2 - ω)) • (Bᴴ * diagonal A.diag * B) := by
        rw [hND, show (ω * ω) • A = (ω * ω) • (diagonal A.diag +
          (strictLowerPart A + strictUpperPart A)) from congrArg _ hA']
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2
        module

end StarRing

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] [Nonempty ι]

/-- If the powers of the SOR matrix of a matrix `A` of size at least one with nonzero diagonal
entries tend to zero, then `‖1 - ω‖ < 1`: the powers of `det (sorMatrix A ω) = (1 - ω) ^ n`
tend to zero. -/
theorem norm_one_sub_lt_one_of_isTopologicallyNilpotent_sorMatrix {A : Matrix ι ι 𝕜}
    (hA : ∀ i, A i i ≠ 0) {ω : 𝕜} (h : IsTopologicallyNilpotent (sorMatrix A ω)) :
    ‖1 - ω‖ < 1 := by
  have hdet := ((continuous_id.matrix_det).tendsto 0).comp h
  simp only [Function.comp_def, id, det_pow, det_zero,
    det_sorMatrix fun i ↦ (hA i).isUnit] at hdet
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) (Fintype.card_ne_zero (α := ι)), ← norm_pow]
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 hdet

end NormedField

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜}

/-- For a positive definite matrix `A` and a real relaxation parameter `0 < ω < 2`, the matrix
`A - Gᴴ * A * G` is positive definite, where `G = sorMatrix A ω`: the SOR matrix strictly
contracts the energy form `x ↦ re (star x ⬝ᵥ A *ᵥ x)`. -/
theorem posDef_sub_conjTranspose_sorMatrix_mul_mul_sorMatrix (hA : A.PosDef) {ω : ℝ}
    (hω₀ : 0 < ω) (hω₂ : ω < 2) :
    (A - (sorMatrix A ω)ᴴ * A * sorMatrix A ω).PosDef := by
  have hAd (i : ι) : IsUnit (A i i) := hA.diag_pos.ne'.isUnit
  rw [sub_conjTranspose_sorMatrix_mul_mul_sorMatrix hA.isHermitian hAd
    (RCLike.conj_ofReal ω), ← RCLike.ofReal_ofNat, ← RCLike.ofReal_sub, ← RCLike.ofReal_mul,
    ← RCLike.real_smul_eq_coe_smul]
  refine PosDef.smul ?_ (mul_pos hω₀ (sub_pos.2 hω₂))
  refine (posDef_diagonal_iff.2 fun i ↦ hA.diag_pos).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit ?_)
  exact (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2
    (isUnit_det_diagonal_add_smul_strictLowerPart hAd (ω : 𝕜)))).mul hA.isUnit

/-- For a positive definite matrix `A` and a real relaxation parameter `0 < ω < 2`, the powers of
the SOR matrix tend to zero. -/
theorem isTopologicallyNilpotent_sorMatrix_of_posDef (hA : A.PosDef) {ω : ℝ} (hω₀ : 0 < ω)
    (hω₂ : ω < 2) : IsTopologicallyNilpotent (sorMatrix A ω) :=
  isTopologicallyNilpotent_of_posDef_sub_conjTranspose_mul_mul hA.posSemidef
    (posDef_sub_conjTranspose_sorMatrix_mul_mul_sorMatrix hA hω₀ hω₂)

/-- For a positive definite matrix `A` of size at least one and a real relaxation parameter `ω`,
the powers of the SOR matrix tend to zero if and only if `0 < ω < 2`. -/
theorem isTopologicallyNilpotent_sorMatrix_iff [Nonempty ι] (hA : A.PosDef) {ω : ℝ} :
    IsTopologicallyNilpotent (sorMatrix A ω) ↔ 0 < ω ∧ ω < 2 := by
  refine ⟨fun h ↦ ?_, fun h ↦ isTopologicallyNilpotent_sorMatrix_of_posDef hA h.1 h.2⟩
  have h₁ := norm_one_sub_lt_one_of_isTopologicallyNilpotent_sorMatrix
    (fun i ↦ hA.diag_pos.ne') h
  rw [← RCLike.ofReal_one, ← RCLike.ofReal_sub, RCLike.norm_ofReal, abs_sub_lt_iff] at h₁
  constructor <;> linarith

/-- The direction of the theorem of Ostrowski and Reich from `0 < ω < 2` to convergence: for a
positive definite matrix `A` and a real relaxation parameter `0 < ω < 2`, the SOR iterates
converge to the solution `A⁻¹ *ᵥ b` of `A *ᵥ x = b` from every starting vector `x₀`
(Saad, Theorem 4.10). -/
theorem tendsto_sorIterate_of_posDef (hA : A.PosDef) {ω : ℝ} (hω₀ : 0 < ω) (hω₂ : ω < 2)
    (b x₀ : ι → 𝕜) : Tendsto (sorIterate A ω b x₀) atTop (𝓝 (A⁻¹ *ᵥ b)) := by
  rw [sorIterate_def]
  refine tendsto_stationaryIterate_of_isFixedPt _ _ _
    (isTopologicallyNilpotent_sorMatrix_of_posDef hA hω₀ hω₂) ?_
  rw [isFixedPt_sorMatrix_iff (fun i ↦ hA.diag_pos.ne'.isUnit)
    (mem_nonZeroDivisors_of_ne_zero (RCLike.ofReal_ne_zero.2 hω₀.ne')), mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit), one_mulVec]

/-- The theorem of Ostrowski and Reich: for a positive definite matrix `A` of size at least one
and a real relaxation parameter `ω`, the SOR iterates converge to the solution `A⁻¹ *ᵥ b` of
`A *ᵥ x = b` for every right-hand side `b` and every starting vector `x₀` if and only if
`0 < ω < 2`. -/
theorem forall_tendsto_sorIterate_iff [Nonempty ι] (hA : A.PosDef) {ω : ℝ} :
    (∀ b x₀ : ι → 𝕜, Tendsto (sorIterate A ω b x₀) atTop (𝓝 (A⁻¹ *ᵥ b))) ↔ 0 < ω ∧ ω < 2 := by
  refine ⟨fun h ↦ (isTopologicallyNilpotent_sorMatrix_iff hA).1 ?_,
    fun h b x₀ ↦ tendsto_sorIterate_of_posDef hA h.1 h.2 b x₀⟩
  -- With `b = 0` the iterates are `sorMatrix A ω ^ k *ᵥ x₀`, and they tend to `0`.
  refine tendsto_iff_forall_tendsto_mulVec.2 fun x₀ ↦ ?_
  have h₀ := h 0 x₀
  simp only [sorIterate_def, mulVec_zero, smul_zero] at h₀
  rw [zero_mulVec]
  exact h₀.congr fun k ↦ by simp [stationaryIterate_eq]

end RCLike

end Matrix
