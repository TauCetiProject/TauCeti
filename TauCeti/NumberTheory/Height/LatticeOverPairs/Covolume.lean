/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import TauCeti.NumberTheory.GeometryOfNumbers.Covolume.Basic
public import TauCeti.NumberTheory.Height.LatticeOverPairs.Basic

import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Covolume bounds for twisted lattices

A finite family in a twisted lattice is measured by the Gram determinant of its distinguished
lift, after applying a field automorphism to the rational-metric coordinates. Bounds on the
individual squared norms give a covolume bound and pay for adding vectors to a family. The same
bound controls the conjugates of the original Gram determinant, as needed for the product formula.

The normalization is that of `New.TwistedLattice.CovolumeLe` in
`New/Reduction/Lattices/TwistedLattice.lean` of [grh-lean](https://github.com/lsernau/grh-lean)
at `72fead1`. The matrix inequalities are supplied by `Matrix.CovolumeLE`.
-/

public section

open Matrix
open scoped ComplexOrder

namespace TauCeti.TwistedLattice

variable {T C V : Type*} [One T] [Fintype C] [AddCommMonoid V] [Module ℂ V]
  {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
  (L : TwistedLattice S C V)

/-- The columns of the matrix are the coordinates of the distinguished lifted vectors. -/
noncomputable def liftCoordMatrix {n : Type*} (y : n → V) : Matrix C n ℂ :=
  Matrix.of fun i j ↦ L.coord (L.lift 1 (y j)) i

/-- Evaluate a coordinate column of the distinguished lift. -/
@[simp] theorem liftCoordMatrix_apply {n : Type*} (y : n → V) (i : C) (j : n) :
    L.liftCoordMatrix y i j = L.coord (L.lift 1 (y j)) i := (rfl)

/-- Concatenating families concatenates the columns of their coordinate matrices. -/
@[simp] theorem liftCoordMatrix_sumElim {n p : Type*} (y : n → V) (z : p → V) :
    L.liftCoordMatrix (Sum.elim y z) = fromCols (L.liftCoordMatrix y) (L.liftCoordMatrix z) := by
  ext i (j | j) <;> simp [fromCols]

/-- The distinguished lift's Gram matrix is computed from its columns and the rational metric. -/
theorem gram_lift_eq {n : Type*} (y : n → V) :
    Matrix.gram ℂ (L.lift 1 ∘ y) =
      (L.liftCoordMatrix y)ᴴ * L.gram.map (algebraMap ℚ ℂ) * L.liftCoordMatrix y := by
  ext i j
  simp only [Matrix.gram_apply, Function.comp_apply, L.inner_eq_dotProduct,
    Matrix.conjTranspose_mul_mul_apply, Matrix.col_apply', liftCoordMatrix_apply]

/-- The norm of each diagonal entry of the conjugated coordinate Gram matrix is the
corresponding squared norm of the vector in the twisted lattice. -/
@[simp] theorem norm_diag_liftCoordMatrix {n : Type*} (y : n → V) (σ : ℂ ≃+* ℂ) (j : n) :
    ‖(((L.liftCoordMatrix y).map σ)ᴴ * L.gram.map (algebraMap ℚ ℂ) *
      (L.liftCoordMatrix y).map σ) j j‖ = L.normSqAt σ (y j) := by
  simp only [Matrix.conjTranspose_mul_mul_apply, Matrix.col_apply', Matrix.map_apply,
    liftCoordMatrix_apply]
  exact L.norm_dotProduct_liftCoord σ (y j)

/-- A logarithmic squared covolume bound on the distinguished lifted family, uniform after
applying any complex field automorphism to the coordinates. -/
def CovolumeLE {n : Type*} [Fintype n] [DecidableEq n] (y : n → V) (c : ℝ) : Prop :=
  (L.liftCoordMatrix y).CovolumeLE L.gram c

/-- The covolume bound is the matrix covolume bound in distinguished lift coordinates. -/
theorem covolumeLE_iff {n : Type*} [Fintype n] [DecidableEq n] {y : n → V} {c : ℝ} :
    L.CovolumeLE y c ↔ (L.liftCoordMatrix y).CovolumeLE L.gram c := (Iff.rfl)

/-- For a singleton family the Gram determinant is the squared norm of its only vector. -/
theorem covolumeLE_iff_of_unique {n : Type*} [Unique n] [Fintype n] [DecidableEq n]
    {y : n → V} {c : ℝ} :
    L.CovolumeLE y c ↔ ∀ σ : ℂ ≃+* ℂ, L.normSqAt σ (y default) ≤ Real.exp c := by
  rw [L.covolumeLE_iff, Matrix.covolumeLE_iff]
  simp only [Matrix.det_unique, norm_diag_liftCoordMatrix]

variable {L} {n p : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  {y : n → V} {z : p → V} {c d : ℝ}

/-- Uniform bounds on the individual logarithmic squared norms give a covolume bound with
budget equal to their sum. -/
theorem covolumeLE_sum_of_normSqAt_le {h : n → ℝ}
    (hy : ∀ (σ : ℂ ≃+* ℂ) i, L.normSqAt σ (y i) ≤ Real.exp (h i)) :
    L.CovolumeLE y (∑ i, h i) :=
  L.covolumeLE_iff.mpr <| Matrix.covolumeLE_sum_of_forall_norm_diag_le
    L.posDef_gram.posSemidef (by simpa only [norm_diag_liftCoordMatrix] using hy)

/-- A uniform bound on the logarithmic squared norms gives a covolume bound with budget the
cardinality of the family times the bound. This is the uniform-budget form of
`covolumeLE_sum_of_normSqAt_le`, Hadamard's inequality with a constant budget. -/
theorem covolumeLE_of_normSqAt_le {h : ℝ}
    (hy : ∀ (σ : ℂ ≃+* ℂ) i, L.normSqAt σ (y i) ≤ Real.exp h) :
    L.CovolumeLE y (Fintype.card n * h) := by
  have hsum := covolumeLE_sum_of_normSqAt_le (h := fun _ ↦ h) hy
  simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum

/-- The union of two families has covolume budget at most the sum of their budgets.
In particular, added vectors may be charged their individual logarithmic squared lengths. -/
theorem CovolumeLE.sumElim (hy : L.CovolumeLE y c) (hz : L.CovolumeLE z d) :
    L.CovolumeLE (Sum.elim y z) (c + d) := by
  rw [L.covolumeLE_iff, liftCoordMatrix_sumElim]
  exact (L.covolumeLE_iff.mp hy).fromCols (L.covolumeLE_iff.mp hz) L.posDef_gram.posSemidef

/-- The covolume budget bounds every field conjugate of the Gram determinant of the
distinguished lift. The automorphism need not preserve the complex inner product. -/
theorem CovolumeLE.norm_map_det_gram_le (hy : L.CovolumeLE y c) (σ : ℂ ≃+* ℂ) :
    ‖σ (Matrix.gram ℂ (L.lift 1 ∘ y)).det‖ ≤ Real.exp c := by
  rw [L.gram_lift_eq]
  exact (L.covolumeLE_iff.mp hy).norm_map_det_conjTranspose_mul_mul_le L.posDef_gram.posSemidef σ

/-- A family whose distinguished coordinates are the rational columns `Y` has covolume at most
`c` exactly when its rational Gram determinant is at most `exp c`. -/
theorem covolumeLE_iff_det_le {Y : Matrix C n ℚ}
    (hY : ∀ i j, L.coord (L.lift 1 (y j)) i = Y i j) :
    L.CovolumeLE y c ↔ ((Yᵀ * L.gram * Y).det : ℝ) ≤ Real.exp c := by
  have hA : L.liftCoordMatrix y = Y.map (algebraMap ℚ ℂ) := by
    ext i j
    simp [hY]
  rw [covolumeLE_iff, hA, Matrix.covolumeLE_map_algebraMap_iff, abs_of_nonneg
    (by exact_mod_cast Matrix.det_transpose_mul_mul_nonneg L.posDef_gram.posSemidef Y)]

/-- A family with rational coordinates `Y` and nonzero Gram determinant has covolume at most `c`
exactly when the logarithm of its Gram determinant is at most `c`. -/
theorem covolumeLE_iff_log_det_le {Y : Matrix C n ℚ}
    (hY : ∀ i j, L.coord (L.lift 1 (y j)) i = Y i j) (hdet : (Yᵀ * L.gram * Y).det ≠ 0) :
    L.CovolumeLE y c ↔ Real.log (Yᵀ * L.gram * Y).det ≤ c := by
  have hpos : (0 : ℝ) < (Yᵀ * L.gram * Y).det := by
    exact_mod_cast (Matrix.det_transpose_mul_mul_nonneg L.posDef_gram.posSemidef Y).lt_of_ne'
      hdet
  rw [covolumeLE_iff_det_le hY, Real.log_le_iff_le_exp hpos]

end TauCeti.TwistedLattice
