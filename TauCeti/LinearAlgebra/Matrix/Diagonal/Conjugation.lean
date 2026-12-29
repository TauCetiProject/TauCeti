/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Eigenspace.PositiveEigenbasis
public import TauCeti.Algebra.Algebra.Unipotent
public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# A diagonal adjoint action from a matrix eigenbasis

In an eigenbasis with positive eigenvalues, conjugation multiplies
entry `(i, j)` by the ratio of eigenvalues `d i / d j`.
-/

public section

open Module.End (PositiveEigenbasis)
open Matrix Module

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Module.End.PositiveEigenbasis

variable {s : (Matrix ι ι ℝ)ˣ} (b : Basis κ ℝ (ι → ℝ)) {d : κ → ℝ} (hd : ∀ i, 0 < d i)
  (he : ∀ i, (s : Matrix ι ι ℝ) *ᵥ b i = d i • b i)

/-- If `b` is an eigenbasis of `s` with positive eigenvalues `d`, the conjugation action
`Units.conjLinear ℝ s` has positive eigenbasis `b.endMatrix` with eigenvalue
`d i / d j` at `(i, j)`. -/
noncomputable def ofMatrixConj (b : Basis κ ℝ (ι → ℝ)) (hd : ∀ i, 0 < d i)
    (he : ∀ i, (s : Matrix ι ι ℝ) *ᵥ b i = d i • b i) :
    PositiveEigenbasis (Units.conjLinear ℝ s) (κ × κ) where
  b := b.endMatrix
  eigenvalue ij := d ij.1 / d ij.2
  eigenvalue_pos ij := div_pos (hd _) (hd _)
  apply_basis a := by
    have hs : LinearMap.toMatrix b b (s : Matrix ι ι ℝ).mulVecLin = Matrix.diagonal d := by
      rw [b.toMatrix_eq_diagonal_iff]
      simpa only [Matrix.mulVecLin_apply] using he
    obtain ⟨i, j⟩ := a
    apply Matrix.toLin'.injective
    apply (LinearMap.toMatrix b b).injective
    rw [Units.conjLinear_apply, Units.inv_eq_val_inv, map_smul, map_smul]
    simp only [Matrix.toLin'_apply', Matrix.mulVecLin_mul, LinearMap.toMatrix_comp b b b,
      hs, b.toMatrix_mulVecLin_inv_eq_diagonal he, Basis.toMatrix_mulVecLin_endMatrix,
      TauCeti.diagonal_mul_single_mul_diagonal, Matrix.smul_single, mul_one, Pi.inv_apply,
      smul_eq_mul, div_eq_mul_inv]

@[simp] theorem ofMatrixConj_b : (ofMatrixConj b hd he).b = b.endMatrix := (rfl)

@[simp] theorem ofMatrixConj_eigenvalue (a : κ × κ) :
    (ofMatrixConj b hd he).eigenvalue a = d a.1 / d a.2 := (rfl)

end Module.End.PositiveEigenbasis
