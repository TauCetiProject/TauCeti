/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.PositiveEigenbasis
public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.Topology.Algebra.Group.MatrixCoordinates
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# A diagonal adjoint action from a matrix eigenbasis

In an eigenbasis with positive eigenvalues, conjugation multiplies
entry `(i, j)` by the ratio of eigenvalues `d i / d j`.
-/

public section

open Module.End (PositiveEigenbasis)
open Matrix Module
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Module.End.PositiveEigenbasis

variable {s : (Matrix ι ι ℝ)ˣ} (b : Basis ι ℝ (ι → ℝ)) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
  (he : ∀ i, (s : Matrix ι ι ℝ) *ᵥ b i = d i • b i)

/-- Conjugation by a split matrix acts diagonally on the matrix algebra. -/
noncomputable def ofMatrix (b : Basis ι ℝ (ι → ℝ)) (hd : ∀ i, 0 < d i)
    (he : ∀ i, (s : Matrix ι ι ℝ) *ᵥ b i = d i • b i) :
    PositiveEigenbasis (Units.conjLinear ℝ s) (ι × ι) where
  b := b.matrixBasis
  eigenvalue ij := d ij.1 / d ij.2
  eigenvalue_pos ij := div_pos (hd _) (hd _)
  apply_basis a := by
    let φ := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
    have hs : φ s.val = Matrix.diagonal d :=
      (b.toMatrix_eq_diagonal_iff b (Matrix.mulVecLin s.val) d).2 he
    have hi : φ s.inv = Matrix.diagonal d⁻¹ := by
      have hu : (Units.map φ.toMonoidHom s : Matrix ι ι ℝ) = Matrix.diagonal d := by
        rw [Units.coe_map]
        exact hs
      have h := TauCeti.coe_inv_of_coe_eq_diagonal hu
      rw [Units.coe_map_inv] at h
      rw [Units.inv_eq_val_inv]
      exact h
    have hb (ij : ι × ι) : φ (b.matrixBasis ij) = Matrix.stdBasis ℝ ι ι ij := by
      unfold φ
      rw [Basis.matrixBasis_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, Basis.end_apply]
      exact LinearMap.toMatrix_toLin b b _
    obtain ⟨i, j⟩ := a
    apply φ.injective
    rw [Units.conjLinear_apply, map_mul, map_mul, hs, hi, map_smul, hb,
      Matrix.stdBasis_eq_single, TauCeti.diagonal_mul_single_mul_diagonal, Matrix.smul_single]
    simp only [mul_one, Pi.inv_apply, smul_eq_mul, div_eq_mul_inv]

@[simp] theorem ofMatrix_b : (ofMatrix b hd he).b = b.matrixBasis := (rfl)

@[simp] theorem ofMatrix_eigenvalue (a : ι × ι) :
    (ofMatrix b hd he).eigenvalue a = d a.1 / d a.2 := (rfl)

end Module.End.PositiveEigenbasis
