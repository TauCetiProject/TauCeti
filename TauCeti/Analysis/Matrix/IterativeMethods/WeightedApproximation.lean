/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.Galerkin
public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Analysis.Matrix.PosSemidef.WeightedBound
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.PosSemidef.WeightedPower

/-!
# Weighted approximation for symmetric multigrid

A symmetric smoother at a Galerkin fine level has an approximate inverse `N = W⁻¹`
where the Hermitian weight `W` dominates the system matrix `A`. In particular,
`W` is positive definite. If the usual approximation property holds with constant
`C_A` and the weight satisfies `‖W‖ ≤ C_W ‖A‖`, then the inverse defect
`A⁻¹ - p A_c⁻¹ r` is bounded above by `C_A C_W W⁻¹` in the Loewner order.
This is the weighted approximation property used in symmetric multigrid convergence.

The smoother `S = 1 - W⁻¹ A` is self-adjoint for the energy form of `A`, and it is positive for it
if `A` is positive semidefinite. In the energy form, the weighted approximation property with
constant `C` bounds the coarse-grid correction `K` by `A K ≤ C A W⁻¹ A`.

## Main results

* `TauCeti.LevelHierarchy.IsSymmetricSmoother`: the symmetric smoothers.
* `TauCeti.LevelHierarchy.IsSymmetricSmoother.posSemidef_mul_smoother` and
  `TauCeti.LevelHierarchy.IsSymmetricSmoother.conjTranspose_smoother_pow_mul`: `A S` is positive
  semidefinite if `A` is, and `(S ^ m)ᴴ A = A S ^ m`.
* `TauCeti.LevelHierarchy.IsSymmetricSmoother.mul_inv_weight_mul` and
  `TauCeti.LevelHierarchy.IsSymmetricSmoother.conjTranspose_smoother_pow_mul_mul`:
  `A W⁻¹ A = A (1 - S)`, and `(S ^ m)ᴴ (A T) S ^ m = A S ^ (2 m) T` if `T` commutes with `S`.
* `TauCeti.LevelHierarchy.isSymmetricSmoother_richardson`: Richardson's iteration with damping
  `Λ⁻¹` is a symmetric smoother with weight `Λ I` if `A ≤ Λ I`.
* `TauCeti.LevelHierarchy.approximationProperty_weighted`: the weighted approximation property.
* `TauCeti.LevelHierarchy.IsGalerkinLevel.nonneg_of_posSemidef_smul_inv_sub`: its constant is
  nonnegative at a nonempty Galerkin fine level with a symmetric smoother.
* `TauCeti.LevelHierarchy.posSemidef_smul_sub_mul_coarseCorrection`: its energy form.

## References

* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Applied Mathematical Sciences 95, Springer, 2016, (11.81), (11.83), p. 308, and
  Remark 11.57, p. 309.
-/

public section

open Matrix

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

/-- For a symmetric smoother `S`, if `A_{ℓ+1}` is positive semidefinite, then so is
`A_{ℓ+1} * S`. -/
theorem IsSymmetricSmoother.posSemidef_mul_smoother [AddLeftMono K]
    {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) K} {ℓ : ℕ}
    (hW : H.IsSymmetricSmoother W ℓ) (hA : (H.A (ℓ + 1)).PosSemidef) :
    (H.A (ℓ + 1) * H.smoother (ℓ + 1)).PosSemidef := by
  rw [smoother_def, hW.N_eq]
  exact hA.mul_one_sub_inv_mul hW.posSemidef_sub

/-- For a symmetric smoother `S`, `(S ^ m)ᴴ * A_{ℓ+1} = A_{ℓ+1} * S ^ m`. -/
theorem IsSymmetricSmoother.conjTranspose_smoother_pow_mul
    {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) K} {ℓ : ℕ}
    (hW : H.IsSymmetricSmoother W ℓ) (m : ℕ) :
    (H.smoother (ℓ + 1) ^ m)ᴴ * H.A (ℓ + 1) = H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ m := by
  have hA : (H.A (ℓ + 1)).IsHermitian := by
    simpa using hW.isHermitian_weight.sub hW.posSemidef_sub.isHermitian
  have h : SemiconjBy (H.A (ℓ + 1)) (H.smoother (ℓ + 1)) (H.smoother (ℓ + 1))ᴴ := by
    simp only [SemiconjBy, smoother_def, hW.N_eq, conjTranspose_sub, conjTranspose_one,
      conjTranspose_mul, hA.eq, hW.isHermitian_weight.inv.eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  rw [conjTranspose_pow]
  exact (h.pow_right m).eq.symm

/-- For a symmetric smoother `S = 1 - W⁻¹ A`, `A W⁻¹ A = A (1 - S)`. -/
theorem IsSymmetricSmoother.mul_inv_weight_mul
    {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) K} {ℓ : ℕ}
    (hW : H.IsSymmetricSmoother W ℓ) :
    H.A (ℓ + 1) * (W (ℓ + 1))⁻¹ * H.A (ℓ + 1) = H.A (ℓ + 1) * (1 - H.smoother (ℓ + 1)) := by
  rw [smoother_def, hW.N_eq, sub_sub_cancel, Matrix.mul_assoc]

/-- For a symmetric smoother `S` and a matrix `T` commuting with `S`,
`(S ^ m)ᴴ (A T) S ^ m = A S ^ (2 m) T`. -/
theorem IsSymmetricSmoother.conjTranspose_smoother_pow_mul_mul
    {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) K} {ℓ : ℕ}
    (hW : H.IsSymmetricSmoother W ℓ) {T : Matrix (Fin (H.size (ℓ + 1))) (Fin (H.size (ℓ + 1))) K}
    (hT : Commute T (H.smoother (ℓ + 1))) (m : ℕ) :
    (H.smoother (ℓ + 1) ^ m)ᴴ * (H.A (ℓ + 1) * T) * H.smoother (ℓ + 1) ^ m =
      H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ (2 * m) * T := by
  rw [← Matrix.mul_assoc, hW.conjTranspose_smoother_pow_mul m, Matrix.mul_assoc _ T,
    (hT.pow_right m).eq, two_mul, pow_add]
  simp only [Matrix.mul_assoc]

/-- **Richardson's iteration is a symmetric smoother**: if `A_{ℓ+1} ≤ Λ_{ℓ+1} I` in the Loewner
order and `N_{ℓ+1} = Λ_{ℓ+1}⁻¹ I`, then the weight is `W = Λ I`. The damping may lie in a semifield
`S` of self-adjoint scalars, such as `ℝ` for complex matrices. For Hermitian `A_{ℓ+1}` over `ℝ` or
`ℂ`, the first condition follows from `‖A_{ℓ+1}‖ ≤ Λ_{ℓ+1}` in the Euclidean operator norm, by
`Matrix.IsHermitian.le_smul_one_of_l2_opNorm_le`. -/
theorem isSymmetricSmoother_richardson {S : Type*} [Semifield S] [Star S] [TrivialStar S]
    [Algebra S K] [StarModule S K] {Λ : ℕ → S} {ℓ : ℕ}
    (hΛ : (Λ (ℓ + 1) • 1 - H.A (ℓ + 1)).PosSemidef) (hN : H.N (ℓ + 1) = (Λ (ℓ + 1))⁻¹ • 1) :
    H.IsSymmetricSmoother (fun ℓ ↦ Λ ℓ • 1) ℓ where
  isHermitian_weight := isHermitian_one.smul (IsSelfAdjoint.all _)
  posSemidef_sub := hΛ
  N_eq := by rw [hN, Matrix.nonsing_inv_smul, inv_one]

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

/-- A constant in the weighted approximation property at a nonempty Galerkin fine level with a
symmetric smoother is nonnegative. -/
theorem IsGalerkinLevel.nonneg_of_posSemidef_smul_inv_sub
    {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) 𝕜} {ℓ : ℕ} {C : ℝ}
    (hG : H.IsGalerkinLevel ℓ) (hW : H.IsSymmetricSmoother W ℓ)
    (hC : (C • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef)
    (hsize : 0 < H.size (ℓ + 1)) : 0 ≤ C := by
  have : Nonempty (Fin (H.size (ℓ + 1))) := Fin.pos_iff_nonempty.1 hsize
  have hCW : (C • (W (ℓ + 1))⁻¹).PosSemidef := by
    simpa only [sub_add_cancel] using hC.add (posSemidef_inv_sub_coarse hG)
  have htr := (RCLike.nonneg_iff.1 hCW.trace_nonneg).1
  rw [trace_smul, RCLike.smul_re] at htr
  exact nonneg_of_mul_nonneg_left htr
    (RCLike.pos_iff.1 (hW.posDef_weight hG.posDef_fine).inv.trace_pos).1

/-- The weighted approximation property in the energy form: if `A_{ℓ+1}` is Hermitian and invertible
and `A_{ℓ+1}⁻¹ - p A_ℓ⁻¹ r ≤ C W_{ℓ+1}⁻¹`, then the coarse-grid correction `K` satisfies
`A_{ℓ+1} K ≤ C A_{ℓ+1} W_{ℓ+1}⁻¹ A_{ℓ+1}`. -/
theorem posSemidef_smul_sub_mul_coarseCorrection
    {W : (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) 𝕜} {ℓ : ℕ} {C : ℝ}
    (hA : (H.A (ℓ + 1)).IsHermitian) (hu : IsUnit (H.A (ℓ + 1)))
    (hC : (C • (W (ℓ + 1))⁻¹ -
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ)).PosSemidef) :
    (C • (H.A (ℓ + 1) * (W (ℓ + 1))⁻¹ * H.A (ℓ + 1)) -
      H.A (ℓ + 1) * H.coarseCorrection ℓ).PosSemidef := by
  convert hC.conjTranspose_mul_mul_same (H.A (ℓ + 1)) using 1
  rw [H.coarseCorrection_eq_sub_mul ℓ hu, hA.eq]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]

end TauCeti.LevelHierarchy
