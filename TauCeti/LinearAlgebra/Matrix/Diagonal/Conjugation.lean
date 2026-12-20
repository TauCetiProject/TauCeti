/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.PositiveEigenbasis
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.LinearAlgebra.Matrix.StdBasis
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

namespace Module.Basis

/-- Matrix entries in the given basis as a linear coordinate system. -/
noncomputable def matrixCoordinates (b : Basis ι ℝ (ι → ℝ)) :
    Matrix ι ι ℝ ≃L[ℝ] (ι × ι → ℝ) :=
  let φ := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
  ((Matrix.stdBasis ℝ ι ι).map φ.symm.toLinearEquiv).equivFunL

@[simp] theorem matrixCoordinates_apply (b : Basis ι ℝ (ι → ℝ)) (X : Matrix ι ι ℝ) (i j : ι) :
    b.matrixCoordinates X (i, j) = LinearMap.toMatrix b b (Matrix.mulVecLin X) i j := by
  unfold matrixCoordinates
  rw [Basis.equivFunL_apply, ← Basis.equivFun_apply, Basis.map_equivFun,
    LinearEquiv.trans_apply, Basis.equivFun_apply, Matrix.stdBasis_repr_apply]
  rfl

end Module.Basis

namespace Module.End.PositiveEigenbasis

variable {s : (Matrix ι ι ℝ)ˣ} (b : Basis ι ℝ (ι → ℝ)) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
  (he : ∀ i, (s : Matrix ι ι ℝ) *ᵥ b i = d i • b i)

/-- Conjugation by a split matrix acts diagonally on the matrix algebra. -/
noncomputable def ofMatrix (b : Basis ι ℝ (ι → ℝ)) (hd : ∀ i, 0 < d i)
    (he : ∀ i, (s : Matrix ι ι ℝ) *ᵥ b i = d i • b i) :
    PositiveEigenbasis (Units.conjLinear ℝ s) (ι × ι) where
  b := (Matrix.stdBasis ℝ ι ι).map
    (Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)).symm.toLinearEquiv
  eigenvalue ij := d ij.1 / d ij.2
  eigenvalue_pos ij := div_pos (hd _) (hd _)
  apply_basis a := by
    let φ := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
    have hs : φ s.val = Matrix.diagonal d :=
      (b.toMatrix_eq_diagonal_iff b (Matrix.mulVecLin s.val) d).2 he
    have hi : φ s.inv = Matrix.diagonal d⁻¹ := by
      exact TauCeti.coe_inv_of_coe_eq_diagonal (g := Units.map φ.toMonoidHom s) hs
    obtain ⟨i, j⟩ := a
    apply φ.injective
    rw [Units.conjLinear_apply, map_mul, map_mul, hs, hi, map_smul, Basis.map_apply,
      Matrix.stdBasis_eq_single]
    have hinv (X : Matrix ι ι ℝ) :
        φ ((Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)).symm.toLinearEquiv X) =
          X := φ.apply_symm_apply X
    rw [hinv, TauCeti.diagonal_mul_single_mul_diagonal, Matrix.smul_single]
    simp only [mul_one, Pi.inv_apply, smul_eq_mul, div_eq_mul_inv]

@[simp] theorem ofMatrix_eigenvalue (a : ι × ι) :
    (ofMatrix b hd he).eigenvalue a = d a.1 / d a.2 := (rfl)

@[simp] theorem ofMatrix_equivFun (X : Matrix ι ι ℝ) (a : ι × ι) :
    (ofMatrix b hd he).b.equivFun X a = b.matrixCoordinates X a := (rfl)

end Module.End.PositiveEigenbasis
