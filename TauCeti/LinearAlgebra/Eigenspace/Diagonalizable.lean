/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis
import TauCeti.LinearAlgebra.Eigenspace.Semisimple
import TauCeti.LinearAlgebra.Eigenspace.Split
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Diagonalizable matrices are conjugate to diagonal ones in the special linear group

An endomorphism `f` of a finite-dimensional vector space is diagonalizable when its eigenspaces
span the space, `⨆ μ, f.eigenspace μ = ⊤`; over an algebraically closed field this is the case
exactly when `f` is semisimple (`Module.End.IsSemisimple.iSup_eigenspace_eq_top` and
`TauCeti.isSemisimple_of_iSup_eigenspace_eq_top`), and it then has a basis of eigenvectors
(`Module.End.exists_basis_apply_eq_smul`). This file turns that basis, for a square matrix `A`,
into a matrix `P` of determinant one with `A * P = P * diagonal d`. So a diagonalizable matrix is
conjugate to a diagonal matrix inside the special linear group, not merely inside the general
linear group: a column of `P` may be rescaled by the inverse of the determinant without changing
the eigenvector it holds. Conversely, a matrix conjugate to a diagonal matrix is semisimple, over
any field: the columns of the conjugating matrix are eigenvectors spanning the space.

## Main results

* `Matrix.exists_mul_eq_mul_diagonal_of_iSup_eigenspace_eq_top`: a diagonalizable square matrix is
  conjugate to a diagonal matrix by an element of the special linear group.
* `Matrix.isSemisimple_toLin'_of_inv_mul_mul_eq_diagonal`: a square matrix conjugate to a
  diagonal matrix is semisimple.
-/

public section

open Module

variable {K : Type*} [Field K]

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A diagonalizable matrix is conjugate to a diagonal matrix in the special linear group**: if
the eigenspaces of `A` span `n → K`, then `A * P = P * diagonal d` for some `P` of determinant
one. The columns of `P` are eigenvectors of `A`, rescaled to make the determinant one.
-/
theorem exists_mul_eq_mul_diagonal_of_iSup_eigenspace_eq_top {A : Matrix n n K}
    (hA : ⨆ μ : K, Module.End.eigenspace A.mulVecLin μ = ⊤) :
    ∃ (P : SpecialLinearGroup n K) (d : n → K), A * P = P * diagonal d := by
  obtain ⟨b, d, hbd⟩ := Module.End.exists_basis_apply_eq_smul hA
  let e := b.indexEquiv (Pi.basisFun K n)
  -- The matrix whose columns are the eigenvectors `b (e.symm j)`.
  let Q : Matrix n n K := (Pi.basisFun K n).toMatrix (b.reindex e)
  have hQ : A * Q = Q * diagonal (d ∘ e.symm) := by
    ext i j
    have h := congrFun (hbd (e.symm j)) i
    simp only [mulVecLin_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [Matrix.mul_apply, mul_diagonal]
    simp only [Q, Basis.toMatrix_apply, Pi.basisFun_repr, Basis.reindex_apply,
      Function.comp_apply]
    exact h.trans (mul_comm _ _)
  have hdet : IsUnit Q.det := by
    simpa only [Q, Basis.det_apply] using (Pi.basisFun K n).isUnit_det (b.reindex e)
  -- Rescale the columns of `Q` to make the determinant one.
  obtain ⟨u, hu⟩ := TauCeti.exists_det_mul_diagGL_eq_one (GeneralLinearGroup.mk'' Q hdet)
  refine ⟨⟨Q * diagonal fun i => (u i : K), ?_⟩, d ∘ e.symm, ?_⟩
  · simpa [GeneralLinearGroup.val_det_apply] using congrArg Units.val hu
  dsimp only
  rw [← mul_assoc, hQ, mul_assoc, mul_assoc, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg (Q * ·) (congrArg diagonal (funext fun i => mul_comm _ _))

/-- **A matrix conjugate to a diagonal matrix is semisimple**: if `E⁻¹ * B * E = diagonal d` for
an invertible `E`, the columns of `E` are eigenvectors of `B` forming a basis. -/
theorem isSemisimple_toLin'_of_inv_mul_mul_eq_diagonal {B : Matrix n n K} {E : GL n K}
    {d : n → K} (h : (↑E⁻¹ : Matrix n n K) * B * E = diagonal d) :
    Module.End.IsSemisimple (toLin' B) := by
  have hBE : B * E = E * diagonal d := by
    simp [← h, mul_assoc]
  -- The basis of columns of `E`.
  let b := (Pi.basisFun K n).map (GeneralLinearGroup.toLin E).toLinearEquiv
  refine TauCeti.isSemisimple_of_iSup_eigenspace_eq_top
    (b.iSup_eigenspace_eq_top (a := d) fun j ↦ ?_)
  simp only [b, Basis.map_apply, Pi.basisFun_apply, LinearMap.GeneralLinearGroup.coe_toLinearEquiv,
    GeneralLinearGroup.toLin_apply, toLin'_apply', mulVecLin_apply]
  rw [mulVec_mulVec, hBE, ← mulVec_mulVec, diagonal_mulVec_single, ← mulVec_smul,
    ← Pi.single_smul', smul_eq_mul]

end Matrix
