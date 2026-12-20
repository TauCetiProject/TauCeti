/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Determinant.DiagonalGrowth
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# A diagonal adjoint action from a matrix eigenbasis

In an eigenbasis with positive eigenvalues, conjugation multiplies
entry `(i, j)` by the ratio of eigenvalues `d i / d j`.
-/

@[expose] public section

open Module.End (PositiveEigenbasis)
open Matrix Module
open scoped Matrix.Norms.Operator

namespace LinearMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix entries in a given basis as a linear coordinate system. -/
noncomputable def matrixCoordinates (b : Basis ι ℝ (ι → ℝ)) :
    Matrix ι ι ℝ ≃L[ℝ] (ι × ι → ℝ) :=
  ((Matrix.toLin'.trans (LinearMap.toMatrix b b)).trans
    ((Matrix.ofLinearEquiv ℝ).symm.trans (LinearEquiv.curry ℝ ℝ ι ι).symm)).toContinuousLinearEquiv

theorem matrixCoordinates_apply (b : Basis ι ℝ (ι → ℝ)) (X : Matrix ι ι ℝ) (i j : ι) :
    matrixCoordinates b X (i, j) = LinearMap.toMatrix b b (Matrix.mulVecLin X) i j := rfl

private theorem toMatrix_mulVecLin_mul (b : Basis ι ℝ (ι → ℝ)) (X Y : Matrix ι ι ℝ) :
    LinearMap.toMatrix b b (Matrix.mulVecLin (X * Y)) =
      LinearMap.toMatrix b b (Matrix.mulVecLin X) *
        LinearMap.toMatrix b b (Matrix.mulVecLin Y) := by
  rw [Matrix.mulVecLin_mul, LinearMap.toMatrix_comp b b b]

private theorem toMatrix_eigenbasis (b : Basis ι ℝ (ι → ℝ)) {X : Matrix ι ι ℝ}
    {d : ι → ℝ} (he : ∀ i, X *ᵥ b i = d i • b i) :
    LinearMap.toMatrix b b (Matrix.mulVecLin X) = Matrix.diagonal d := by
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.mulVecLin_apply, he, map_smul, b.repr_self,
    _root_.smul_apply, Finsupp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h]

/-- Conjugation by a split matrix acts diagonally on the matrix algebra. -/
noncomputable def _root_.Module.End.PositiveEigenbasis.ofMatrix {s : (Matrix ι ι ℝ)ˣ}
    (b : Basis ι ℝ (ι → ℝ)) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
    (he : ∀ i, (s : Matrix ι ι ℝ) *ᵥ b i = d i • b i) :
    PositiveEigenbasis (Units.conjLinear ℝ s) (ι × ι) where
  b := Basis.ofEquivFun (matrixCoordinates b).toLinearEquiv
  eigenvalue ij := d ij.1 / d ij.2
  eigenvalue_pos ij := div_pos (hd _) (hd _)
  apply_basis a := by
    let e := (matrixCoordinates b).toLinearEquiv
    have hdiag (X : Matrix ι ι ℝ) (i j : ι) :
        e (Units.conjLinear ℝ s X) (i, j) = d i / d j * e X (i, j) := by
      have hm : Units.conjLinear ℝ s X * s.val = s.val * X := by
        rw [Units.conjLinear_apply, mul_assoc, Units.inv_val, mul_one]
      have h := congrArg (fun Y ↦ LinearMap.toMatrix b b (Matrix.mulVecLin Y) i j) hm
      rw [toMatrix_mulVecLin_mul, toMatrix_mulVecLin_mul, toMatrix_eigenbasis b he,
        Matrix.mul_diagonal, Matrix.diagonal_mul] at h
      rw [div_mul_eq_mul_div, eq_div_iff (hd j).ne']
      exact h
    apply e.injective
    ext ⟨i, j⟩
    rw [hdiag, map_smul, Pi.smul_apply, smul_eq_mul]
    change _ * e (Basis.ofEquivFun e a) (i, j) = _ * e (Basis.ofEquivFun e a) (i, j)
    rw [Basis.coe_ofEquivFun, LinearEquiv.apply_symm_apply]
    by_cases h : (i, j) = a
    · subst a
      rfl
    · simp [h]

end LinearMap
