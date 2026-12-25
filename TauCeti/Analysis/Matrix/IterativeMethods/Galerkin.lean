/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Matrix.IterativeMethods.TwoGrid.Basic
import TauCeti.LinearAlgebra.Matrix.Hermitian.Basic
import TauCeti.LinearAlgebra.Matrix.SchurComplement.Basic

/-!
# Galerkin coarse-grid correction

In a Galerkin hierarchy, restriction is the adjoint of prolongation and the coarse matrix is
the compression of the fine matrix. For a positive definite fine matrix `A` and an invertible
coarse matrix `A_c = pᴴ A p`, the inverse defect `A⁻¹ - p A_c⁻¹ pᴴ` is positive semidefinite.
This is the positivity needed in the energy-norm analysis of symmetric multigrid.

## Main results

* `TauCeti.LevelHierarchy.IsGalerkinProduct`: the invertible Galerkin coarse matrix.
* `TauCeti.LevelHierarchy.IsGalerkinProduct.prol_mulVec_injective`: prolongation is injective,
  so `TauCeti.LevelHierarchy.IsGalerkinProduct.size_le`: over a nontrivial ring, the coarse level
  is not larger than the fine one.
* `TauCeti.LevelHierarchy.IsGalerkinProduct.coarseCorrection_mul_prol` and
  `TauCeti.LevelHierarchy.IsGalerkinProduct.coarseCorrection_mul_self`: the coarse correction
  annihilates the range of prolongation and is idempotent.
* `TauCeti.LevelHierarchy.IsGalerkinProduct.inv_sub_coarse_mul_mul_self`: the inverse defect
  `Q = A⁻¹ - p A_c⁻¹ r` satisfies `Q A Q = Q`.
* `TauCeti.LevelHierarchy.IsGalerkinLevel`: the symmetric Galerkin setting at a single fine level.
* `TauCeti.LevelHierarchy.IsGalerkinLevel.posDef_coarse`: the coarse matrix is positive definite.
* `TauCeti.LevelHierarchy.posSemidef_inv_sub_coarse`: the Galerkin inverse defect is positive
  semidefinite.
* `TauCeti.LevelHierarchy.IsGalerkinLevel.conjTranspose_prol_mul_mul_inv_sub_coarse`: the inverse
  defect maps into the vectors that are `A`-orthogonal to the range of prolongation.
* `TauCeti.LevelHierarchy.IsGalerkinLevel.posSemidef_mul_coarseCorrection`: the correction
  multiplied on the left by the fine matrix is positive semidefinite.
* `TauCeti.LevelHierarchy.IsGalerkinLevel.mul_coarseCorrection_eq_sub`: the same product written as
  the fine matrix minus a compression of the coarse matrix.
* `TauCeti.LevelHierarchy.IsGalerkinLevel.conjTranspose_coarseCorrection_add_mul_mul`: the energy
  orthogonality of the coarse correction to the range of prolongation, as a Pythagorean identity.

## References

* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Applied Mathematical Sciences 95, Springer, 2016, (11.75a,b), p. 304, and Lemma 11.53 with
  (11.84a), p. 308.
-/

public section

open Matrix

namespace TauCeti.LevelHierarchy

section CommRing

variable {R : Type*} [CommRing R] {H : LevelHierarchy R}

/-- At a Galerkin fine level `ℓ + 1`, the coarse matrix is the invertible product of the
restriction, fine matrix and prolongation, without requiring symmetry. -/
structure IsGalerkinProduct (H : LevelHierarchy R) (ℓ : ℕ) : Prop where
  /-- The coarse matrix is the Galerkin product. -/
  coarse_eq : H.A ℓ = H.restr ℓ * H.A (ℓ + 1) * H.prol ℓ
  /-- The coarse matrix is invertible. -/
  isUnit_coarse : IsUnit (H.A ℓ)

/-- The prolongation of a Galerkin level is injective as a map on coarse vectors. -/
theorem IsGalerkinProduct.prol_mulVec_injective {ℓ : ℕ} (hG : H.IsGalerkinProduct ℓ) :
    Function.Injective (H.prol ℓ).mulVec := by
  have hC := Matrix.mulVec_injective_of_isUnit hG.isUnit_coarse
  intro x y hxy
  apply hC
  simp only [hG.coarse_eq, ← Matrix.mulVec_mulVec, hxy]

/-- At a Galerkin level over a nontrivial ring, the coarse level has at most as many unknowns as the
fine level. -/
theorem IsGalerkinProduct.size_le [Nontrivial R] {ℓ : ℕ} (hG : H.IsGalerkinProduct ℓ) :
    H.size ℓ ≤ H.size (ℓ + 1) :=
  le_of_fin_injective R (H.prol ℓ).mulVecLin hG.prol_mulVec_injective

/-- The Galerkin coarse correction annihilates all prolongated coarse vectors. -/
@[simp]
theorem IsGalerkinProduct.coarseCorrection_mul_prol {ℓ : ℕ} (hG : H.IsGalerkinProduct ℓ) :
    H.coarseCorrection ℓ * H.prol ℓ = 0 := by
  let := hG.isUnit_coarse.invertible
  rw [H.coarseCorrection_def, Matrix.sub_mul, Matrix.one_mul]
  simp only [Matrix.mul_assoc, ← hG.coarse_eq,
    Matrix.inv_mul_of_invertible, Matrix.mul_one, sub_self]

/-- The Galerkin coarse correction is idempotent. -/
@[simp]
theorem IsGalerkinProduct.coarseCorrection_mul_self {ℓ : ℕ} (hG : H.IsGalerkinProduct ℓ) :
    H.coarseCorrection ℓ * H.coarseCorrection ℓ = H.coarseCorrection ℓ := by
  calc
    _ = H.coarseCorrection ℓ *
        (1 - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1)) := by
          rw [← H.coarseCorrection_def]
    _ = _ := by
      simp only [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hG.coarseCorrection_mul_prol,
        Matrix.zero_mul, sub_zero]

/-- If the fine matrix `A` of a Galerkin level is invertible, the inverse defect
`Q = A⁻¹ - p A_c⁻¹ r` satisfies `Q A Q = Q`. -/
theorem IsGalerkinProduct.inv_sub_coarse_mul_mul_self {ℓ : ℕ} (hG : H.IsGalerkinProduct ℓ)
    (hA : IsUnit (H.A (ℓ + 1))) :
    ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) * H.A (ℓ + 1) *
        ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) =
      (H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ := by
  -- `Q A` is the coarse correction, which is idempotent; cancel the last factor `A`.
  refine hA.mul_right_cancel ?_
  rw [Matrix.mul_assoc _ _ (H.A (ℓ + 1)), ← H.coarseCorrection_eq_sub_mul ℓ hA,
    hG.coarseCorrection_mul_self]

end CommRing

variable {K : Type*} [Field K] [PartialOrder K] [StarRing K] {H : LevelHierarchy K}

/-- At a Galerkin fine level `ℓ + 1`, the fine matrix is positive definite, the restriction is the
conjugate transpose of the prolongation, and the coarse matrix is the invertible compression
of the fine matrix by the prolongation. -/
structure IsGalerkinLevel (H : LevelHierarchy K) (ℓ : ℕ) : Prop extends IsGalerkinProduct H ℓ where
  /-- The fine matrix is positive definite. -/
  posDef_fine : (H.A (ℓ + 1)).PosDef
  /-- The restriction is the adjoint of the prolongation. -/
  restr_eq : H.restr ℓ = (H.prol ℓ)ᴴ

/-- At a Galerkin level, the coarse matrix is positive definite. -/
theorem IsGalerkinLevel.posDef_coarse {ℓ : ℕ} (hG : H.IsGalerkinLevel ℓ) :
    (H.A ℓ).PosDef := by
  rw [hG.coarse_eq, hG.restr_eq]
  exact hG.posDef_fine.conjTranspose_mul_mul_same hG.toIsGalerkinProduct.prol_mulVec_injective

/-- In the Galerkin setting, the difference between the fine-grid inverse and the prolongated
coarse-grid inverse is positive semidefinite (Hackbusch, Lemma 11.53). -/
theorem posSemidef_inv_sub_coarse {ℓ : ℕ} (hG : H.IsGalerkinLevel ℓ) :
    ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ).PosSemidef := by
  rw [hG.coarse_eq, hG.restr_eq]
  exact hG.posDef_fine.posSemidef.inv_sub_mul_inv_conjTranspose_mul_mul_mul_conjTranspose
    hG.posDef_fine.isUnit _

/-- At a Galerkin level, `pᴴ A (A⁻¹ - p A_c⁻¹ r) = 0`: the inverse defect maps into the fine
vectors that are `A`-orthogonal to the range of the prolongation. -/
theorem IsGalerkinLevel.conjTranspose_prol_mul_mul_inv_sub_coarse {ℓ : ℕ}
    (hG : H.IsGalerkinLevel ℓ) :
    (H.prol ℓ)ᴴ * H.A (ℓ + 1) * ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) = 0 := by
  -- This is the adjoint of `(A⁻¹ - p A_c⁻¹ r) A p = 0`.
  have h := congrArg Matrix.conjTranspose hG.toIsGalerkinProduct.coarseCorrection_mul_prol
  rwa [H.coarseCorrection_eq_sub_mul ℓ hG.posDef_fine.isUnit, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, (posSemidef_inv_sub_coarse hG).isHermitian.eq,
    hG.posDef_fine.isHermitian.eq, Matrix.conjTranspose_zero, ← Matrix.mul_assoc] at h

/-- Multiplying the Galerkin coarse correction on the left by the fine matrix gives a positive
semidefinite matrix; in particular the product is Hermitian. -/
theorem IsGalerkinLevel.posSemidef_mul_coarseCorrection {ℓ : ℕ} (hG : H.IsGalerkinLevel ℓ) :
    (H.A (ℓ + 1) * H.coarseCorrection ℓ).PosSemidef := by
  rw [H.coarseCorrection_eq_sub_mul ℓ hG.posDef_fine.isUnit, ← Matrix.mul_assoc]
  simpa only [hG.posDef_fine.isHermitian.eq] using
    (posSemidef_inv_sub_coarse hG).conjTranspose_mul_mul_same (H.A (ℓ + 1))

/-- At a Galerkin level, `A_{ℓ+1} K = A_{ℓ+1} - Yᴴ A_ℓ Y` for the coarse-grid correction `K` and
`Y = A_ℓ⁻¹ r A_{ℓ+1}`. -/
theorem IsGalerkinLevel.mul_coarseCorrection_eq_sub {ℓ : ℕ} (hG : H.IsGalerkinLevel ℓ) :
    H.A (ℓ + 1) * H.coarseCorrection ℓ = H.A (ℓ + 1) -
      ((H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1))ᴴ * H.A ℓ * ((H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1)) := by
  have hdet : IsUnit (H.A ℓ).det := (isUnit_iff_isUnit_det _).1 hG.isUnit_coarse
  simp only [H.coarseCorrection_def, conjTranspose_mul, hG.restr_eq, conjTranspose_conjTranspose,
    hG.posDef_fine.isHermitian.eq, hG.posDef_coarse.isHermitian.inv.eq, Matrix.mul_sub,
    Matrix.mul_one, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hdet]

/-- At a Galerkin level, the coarse-grid correction `K` is the energy-orthogonal projection along
the range of the prolongation `p`, so
`(K + p X)ᴴ A_{ℓ+1} (K + p X) = A_{ℓ+1} K + Xᴴ A_ℓ X` for every `X`. -/
theorem IsGalerkinLevel.conjTranspose_coarseCorrection_add_mul_mul {ℓ : ℕ}
    (hG : H.IsGalerkinLevel ℓ) (X : Matrix (Fin (H.size ℓ)) (Fin (H.size (ℓ + 1))) K) :
    (H.coarseCorrection ℓ + H.prol ℓ * X)ᴴ * H.A (ℓ + 1) * (H.coarseCorrection ℓ + H.prol ℓ * X) =
      H.A (ℓ + 1) * H.coarseCorrection ℓ + Xᴴ * H.A ℓ * X := by
  have hK : (H.coarseCorrection ℓ)ᴴ * H.A (ℓ + 1) = H.A (ℓ + 1) * H.coarseCorrection ℓ :=
    hG.posDef_fine.isHermitian.conjTranspose_mul_eq_mul_of_isHermitian_mul
      hG.posSemidef_mul_coarseCorrection.isHermitian
  have hKp : (H.coarseCorrection ℓ)ᴴ * H.A (ℓ + 1) * H.prol ℓ = 0 := by
    rw [hK, Matrix.mul_assoc, hG.coarseCorrection_mul_prol, Matrix.mul_zero]
  have hpK : (H.prol ℓ)ᴴ * H.A (ℓ + 1) * H.coarseCorrection ℓ = 0 := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_zero,
      hG.posDef_fine.isHermitian.eq, Matrix.mul_assoc] using congrArg conjTranspose hKp
  have hKK : (H.coarseCorrection ℓ)ᴴ * H.A (ℓ + 1) * H.coarseCorrection ℓ =
      H.A (ℓ + 1) * H.coarseCorrection ℓ := by
    rw [hK, Matrix.mul_assoc, hG.coarseCorrection_mul_self]
  have hpp : (H.prol ℓ)ᴴ * H.A (ℓ + 1) * H.prol ℓ = H.A ℓ := by
    rw [← hG.restr_eq, ← hG.coarse_eq]
  calc
    _ = (H.coarseCorrection ℓ)ᴴ * H.A (ℓ + 1) * H.coarseCorrection ℓ +
          Xᴴ * ((H.prol ℓ)ᴴ * H.A (ℓ + 1) * H.coarseCorrection ℓ) +
          (H.coarseCorrection ℓ)ᴴ * H.A (ℓ + 1) * H.prol ℓ * X +
          Xᴴ * ((H.prol ℓ)ᴴ * H.A (ℓ + 1) * H.prol ℓ) * X := by
      simp only [conjTranspose_add, conjTranspose_mul, Matrix.add_mul, Matrix.mul_add,
        Matrix.mul_assoc, add_assoc]
    _ = _ := by
      simp only [hKK, hKp, hpK, hpp, Matrix.zero_mul, Matrix.mul_zero, add_zero]

end TauCeti.LevelHierarchy
