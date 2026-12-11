/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.Galerkin
public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.PosSemidef.WeightedBound

/-!
# Weighted approximation for symmetric multigrid

A symmetric smoother at a Galerkin fine level has an approximate inverse `N = W⁻¹`
where the Hermitian weight `W` dominates the system matrix `A`. In particular,
`W` is positive definite. If the usual approximation property holds with constant
`C_A` and the weight satisfies `‖W‖ ≤ C_W ‖A‖`, then the inverse defect
`A⁻¹ - p A_c⁻¹ r` is bounded above by `C_A C_W W⁻¹` in the Loewner order.
This is the weighted approximation property used in symmetric multigrid convergence.

## References

* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Applied Mathematical Sciences 95, Springer, 2016, (11.81), (11.83), p. 308, and
  Remark 11.57, p. 309.
-/

public section

open scoped Matrix

namespace TauCeti.LevelHierarchy

section Field

variable {K : Type*} [Field K] [PartialOrder K] [StarRing K] {H : LevelHierarchy K}

/-- At a symmetric smoother level `ℓ + 1`, the weight matrix is Hermitian, dominates the
fine matrix in the positive-semidefinite order, and its inverse is the approximate inverse. -/
structure IsSymmetricSmoother (H : LevelHierarchy K)
    (W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) K) (ℓ : ℕ) : Prop where
  /-- The weight is Hermitian. -/
  isHermitian_weight : (W (ℓ + 1)).IsHermitian
  /-- The weight dominates the fine system matrix. -/
  posSemidef_sub : (W (ℓ + 1) - H.A (ℓ + 1)).PosSemidef
  /-- The approximate inverse is the inverse of the weight. -/
  N_eq : H.N (ℓ + 1) = (W (ℓ + 1))⁻¹

/-- The weight of a symmetric smoother at a positive definite fine level is positive definite. -/
theorem IsSymmetricSmoother.posDef_weight [AddLeftMono K]
    {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) K}
    {ℓ : ℕ} (hW : H.IsSymmetricSmoother W ℓ) (hA : (H.A (ℓ + 1)).PosDef) :
    (W (ℓ + 1)).PosDef := by
  simpa only [add_sub_cancel] using hA.add_posSemidef hW.posSemidef_sub

end Field

open scoped ComplexOrder Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {H : LevelHierarchy 𝕜}

/-- **Weighted approximation property** (Hackbusch, Remark 11.57): at a Galerkin level with
a symmetric smoother, approximation bound `‖A‖ ‖A⁻¹ - p A_c⁻¹ r‖ ≤ C_A`, and
weight bound `‖W‖ ≤ C_W ‖A‖`, the inverse defect is bounded above by `C_A C_W W⁻¹`
in the Loewner order. Both norm bounds use the Euclidean operator norm. Empty fine levels
are included. -/
theorem approximationProperty_weighted
    {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) 𝕜}
    {ℓ : ℕ} {C_A C_W : ℝ} (hG : H.IsGalerkinLevel ℓ) (hW : H.IsSymmetricSmoother W ℓ)
    (hA : ‖H.A (ℓ + 1)‖ * ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ ≤ C_A)
    (hCW : ‖W (ℓ + 1)‖ ≤ C_W * ‖H.A (ℓ + 1)‖) :
    ((C_A * C_W) • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef := by
  rcases isEmpty_or_nonempty (Fin (H.size (ℓ + 1))) with hEmpty | hNonempty
  · have hz : ((C_A * C_W) • (W (ℓ + 1))⁻¹ -
        ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)) = 0 :=
      Subsingleton.elim _ _
    rw [hz]
    exact Matrix.PosSemidef.zero
  have hpos := hW.posDef_weight hG.posDef_fine
  have hAnorm : 0 < ‖H.A (ℓ + 1)‖ :=
    norm_pos_iff.mpr hG.posDef_fine.isUnit.ne_zero
  have hCW_nonneg : 0 ≤ C_W :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hCW) hAnorm
  apply hpos.posSemidef_smul_inv_sub_of_norm_mul_le (posSemidef_inv_sub_coarse hG).isHermitian
  calc
    _ ≤ (C_W * ‖H.A (ℓ + 1)‖) *
        ‖(H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ‖ :=
      mul_le_mul_of_nonneg_right hCW (norm_nonneg _)
    _ ≤ C_W * C_A := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hA hCW_nonneg
    _ = C_A * C_W := mul_comm _ _

end TauCeti.LevelHierarchy
