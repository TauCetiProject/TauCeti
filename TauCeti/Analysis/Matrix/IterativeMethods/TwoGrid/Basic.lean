/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Level hierarchies and the two-grid matrix

A multigrid method for a linear system `A x = b` works on a hierarchy of levels. Level `ℓ` has
`size ℓ` unknowns, a system matrix `A_ℓ`, a prolongation `p_ℓ` from level `ℓ` to level `ℓ + 1`,
a restriction `r_ℓ` back from level `ℓ + 1` to level `ℓ`, and a smoother: the consistent iteration
`x ↦ x + N_ℓ (b - A_ℓ x)` with iteration matrix `S_ℓ = I - N_ℓ A_ℓ`. Level `0` is the coarsest.

One two-grid step at the fine level `ℓ + 1` applies `ν₁` smoothing steps, then the coarse-grid
correction, then `ν₂` smoothing steps. When `A_ℓ` is invertible, the coarse-grid correction
solves the restricted residual equation exactly on level `ℓ`. The error propagation matrix of the
step is `M^TG(ν₁, ν₂) = S_{ℓ+1}^ν₂ (I - p_ℓ A_ℓ⁻¹ r_ℓ A_{ℓ+1}) S_{ℓ+1}^ν₁`.

The convergence theory of the two-grid method rests on factoring this matrix through
`A_{ℓ+1}⁻¹ - p_ℓ A_ℓ⁻¹ r_ℓ`, whose norm is controlled by the approximation property, and
`A_{ℓ+1} S_{ℓ+1}^ν₁`, whose norm is controlled by the smoothing property. This file proves that
factorization when `A_{ℓ+1}` is invertible. Everything here is algebraic and holds over any
commutative ring; `A⁻¹` is Mathlib's `Matrix.inv`, which is `0` at a singular matrix.

## Main definitions

* `TauCeti.LevelHierarchy`: the sizes, system matrices, prolongations, restrictions and the
  approximate inverses `N_ℓ ≈ A_ℓ⁻¹` defining the smoothers of a multigrid hierarchy.
* `TauCeti.LevelHierarchy.smoother`: the smoothing iteration matrix `S_ℓ = I - N_ℓ A_ℓ`; for
  `N_ℓ = c • I` it is Richardson's `I - c • A_ℓ`
  (`TauCeti.LevelHierarchy.smoother_eq_one_sub_smul`).
* `TauCeti.LevelHierarchy.coarseCorrection`: the coarse-grid correction matrix
  `I - p_ℓ A_ℓ⁻¹ r_ℓ A_{ℓ+1}` at the fine level `ℓ + 1`.
* `TauCeti.LevelHierarchy.twoGridMatrix`: the two-grid iteration matrix `M^TG(ν₁, ν₂)`.

## Main results

* `TauCeti.LevelHierarchy.coarseCorrection_eq_sub_mul`: if `A_{ℓ+1}` is invertible, the
  coarse-grid correction is `(A_{ℓ+1}⁻¹ - p_ℓ A_ℓ⁻¹ r_ℓ) A_{ℓ+1}`.
* `TauCeti.LevelHierarchy.twoGridMatrix_eq`: if `A_{ℓ+1}` is invertible,
  `M^TG(ν₁, ν₂) = S^ν₂ (A_{ℓ+1}⁻¹ - p_ℓ A_ℓ⁻¹ r_ℓ) (A_{ℓ+1} S^ν₁)`.
* `TauCeti.LevelHierarchy.twoGridMatrix_zero_eq`: with no post-smoothing,
  `M^TG(ν, 0) = (A_{ℓ+1}⁻¹ - p_ℓ A_ℓ⁻¹ r_ℓ) (A_{ℓ+1} S^ν)`.

## References

* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Applied Mathematical Sciences 95, Springer, 2016: (11.21) and (11.22a), Lemma 11.11 and (11.23),
  p. 274, for the two-grid matrix, and the proof of Theorem 11.35, p. 301, for its factorization.
* The same factorization `(1 - B A) S^ν = (A⁻¹ - B) (A S^ν)`, for a unit `A` of a normed ring,
  appears in the proof of `NASC.norm_twoGrid_le` in Bastiaan J. Braams's lean-NASC,
  `NASC/Multilevel.lean` at commit 609a366 (https://github.com/bjbraams/lean-NASC).
-/

public section

namespace TauCeti

/-- A multigrid hierarchy over the scalars `R`. Level `ℓ` has `size ℓ` unknowns and system
matrix `A ℓ`; `prol ℓ` maps level `ℓ` to level `ℓ + 1`, `restr ℓ` maps level `ℓ + 1` back to
level `ℓ`, and the smoother at level `ℓ` is the consistent iteration `x ↦ x + N ℓ (b - A ℓ x)`.
Level `0` is the coarsest. -/
structure LevelHierarchy (R : Type*) where
  /-- The number of unknowns at level `ℓ`. -/
  size : ℕ → ℕ
  /-- The system matrix at level `ℓ`. -/
  A : (ℓ : ℕ) → Matrix (Fin (size ℓ)) (Fin (size ℓ)) R
  /-- The prolongation from level `ℓ` to level `ℓ + 1`. -/
  prol : (ℓ : ℕ) → Matrix (Fin (size (ℓ + 1))) (Fin (size ℓ)) R
  /-- The restriction from level `ℓ + 1` to level `ℓ`. -/
  restr : (ℓ : ℕ) → Matrix (Fin (size ℓ)) (Fin (size (ℓ + 1))) R
  /-- The approximate inverse `N_ℓ ≈ A_ℓ⁻¹` that defines the smoother `x ↦ x + N_ℓ (b - A_ℓ x)` at
  level `ℓ`. -/
  N : (ℓ : ℕ) → Matrix (Fin (size ℓ)) (Fin (size ℓ)) R

namespace LevelHierarchy

section NonAssocRing

variable {R : Type*} [NonAssocRing R] (H : LevelHierarchy R)

/-- The smoothing iteration matrix `S_ℓ = I - N_ℓ A_ℓ` at level `ℓ`: the error propagation matrix
of the consistent iteration `x ↦ x + N_ℓ (b - A_ℓ x)`. -/
def smoother (ℓ : ℕ) : Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) R :=
  1 - H.N ℓ * H.A ℓ

theorem smoother_def (ℓ : ℕ) : H.smoother ℓ = 1 - H.N ℓ * H.A ℓ := (rfl)

/-- If `N_ℓ = c • I`, the smoother is Richardson's iteration matrix `S_ℓ = I - c • A_ℓ`. -/
theorem smoother_eq_one_sub_smul {S : Type*} [Monoid S] [DistribMulAction S R]
    [IsScalarTower S R R] {ℓ : ℕ} {c : S} (hN : H.N ℓ = c • 1) :
    H.smoother ℓ = 1 - c • H.A ℓ := by
  rw [smoother_def, hN, Matrix.smul_mul, Matrix.one_mul]

end NonAssocRing

section CommRing

variable {R : Type*} [CommRing R] (H : LevelHierarchy R)

/-- The coarse-grid correction matrix `I - p_ℓ A_ℓ⁻¹ r_ℓ A_{ℓ+1}` at the fine level `ℓ + 1`. When
`A_ℓ` is invertible, it is the error propagation matrix of solving the restricted residual equation
exactly on level `ℓ` and adding the prolongated solution. Otherwise `A_ℓ⁻¹` is Mathlib's totalized
inverse `Matrix.inv`, which is `0` at a singular matrix. -/
noncomputable def coarseCorrection (ℓ : ℕ) :
    Matrix (Fin (H.size (ℓ + 1))) (Fin (H.size (ℓ + 1))) R :=
  1 - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1)

theorem coarseCorrection_def (ℓ : ℕ) :
    H.coarseCorrection ℓ = 1 - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ * H.A (ℓ + 1) := (rfl)

/-- The two-grid iteration matrix `M^TG(ν₁, ν₂) = S^ν₂ (I - p_ℓ A_ℓ⁻¹ r_ℓ A_{ℓ+1}) S^ν₁` at the
fine level `ℓ + 1`, with `ν₁` pre-smoothing and `ν₂` post-smoothing steps. -/
noncomputable def twoGridMatrix (ν₁ ν₂ ℓ : ℕ) :
    Matrix (Fin (H.size (ℓ + 1))) (Fin (H.size (ℓ + 1))) R :=
  H.smoother (ℓ + 1) ^ ν₂ * H.coarseCorrection ℓ * H.smoother (ℓ + 1) ^ ν₁

theorem twoGridMatrix_def (ν₁ ν₂ ℓ : ℕ) :
    H.twoGridMatrix ν₁ ν₂ ℓ =
      H.smoother (ℓ + 1) ^ ν₂ * H.coarseCorrection ℓ * H.smoother (ℓ + 1) ^ ν₁ := (rfl)

/-- Without smoothing steps, the two-grid matrix is the coarse-grid correction matrix. -/
@[simp]
theorem twoGridMatrix_zero_zero (ℓ : ℕ) : H.twoGridMatrix 0 0 ℓ = H.coarseCorrection ℓ := by
  simp [twoGridMatrix_def]

/-- If the fine matrix `A_{ℓ+1}` is invertible, the coarse-grid correction factors as
`I - p_ℓ A_ℓ⁻¹ r_ℓ A_{ℓ+1} = (A_{ℓ+1}⁻¹ - p_ℓ A_ℓ⁻¹ r_ℓ) A_{ℓ+1}`. -/
theorem coarseCorrection_eq_sub_mul (ℓ : ℕ) (hA : IsUnit (H.A (ℓ + 1))) :
    H.coarseCorrection ℓ =
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) * H.A (ℓ + 1) := by
  rw [coarseCorrection_def, Matrix.sub_mul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hA)]

/-- If the fine matrix `A_{ℓ+1}` is invertible, the two-grid matrix factors as
`M^TG(ν₁, ν₂) = S^ν₂ (A_{ℓ+1}⁻¹ - p_ℓ A_ℓ⁻¹ r_ℓ) (A_{ℓ+1} S^ν₁)`. -/
theorem twoGridMatrix_eq (ν₁ ν₂ ℓ : ℕ) (hA : IsUnit (H.A (ℓ + 1))) :
    H.twoGridMatrix ν₁ ν₂ ℓ =
      H.smoother (ℓ + 1) ^ ν₂ * ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) *
        (H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν₁) := by
  rw [twoGridMatrix_def, H.coarseCorrection_eq_sub_mul ℓ hA]
  simp only [Matrix.mul_assoc]

/-- With no post-smoothing and an invertible fine matrix `A_{ℓ+1}`, the two-grid matrix factors
as `M^TG(ν, 0) = (A_{ℓ+1}⁻¹ - p_ℓ A_ℓ⁻¹ r_ℓ) (A_{ℓ+1} S^ν)`. -/
theorem twoGridMatrix_zero_eq (ν ℓ : ℕ) (hA : IsUnit (H.A (ℓ + 1))) :
    H.twoGridMatrix ν 0 ℓ =
      ((H.A (ℓ + 1))⁻¹ - H.prol ℓ * (H.A ℓ)⁻¹ * H.restr ℓ) *
        (H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν) := by
  rw [H.twoGridMatrix_eq ν 0 ℓ hA, pow_zero, Matrix.one_mul]

end CommRing

end LevelHierarchy

end TauCeti
