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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# A diagonal adjoint action from a matrix eigenbasis

In an eigenbasis with positive eigenvalues, conjugation multiplies
entry `(i, j)` by the ratio of eigenvalues `d i / d j`.
-/

public section

open Module.End (PositiveEigenbasis)
open Matrix Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Module.End.PositiveEigenbasis

variable {s : (Matrix ι ι ℝ)ˣ} (b : Basis ι ℝ (ι → ℝ)) {d : ι → ℝ} (hd : ∀ i, 0 < d i)
  (he : ∀ i, (s : Matrix ι ι ℝ) *ᵥ b i = d i • b i)

include he in
private theorem toMatrix_eq_diagonal_and_inv :
    LinearMap.toMatrix b b (Matrix.toLin' s.val) = Matrix.diagonal d ∧
    LinearMap.toMatrix b b (Matrix.toLin' s.inv) = Matrix.diagonal d⁻¹ := by
  let φ := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
  have hs : LinearMap.toMatrix b b (Matrix.toLin' s.val) = Matrix.diagonal d := by
    rw [b.toMatrix_eq_diagonal_iff]
    exact he
  refine ⟨hs, ?_⟩
  have hu : (Units.map (φ : Matrix ι ι ℝ →* Matrix ι ι ℝ) s : Matrix ι ι ℝ) =
      Matrix.diagonal d := by
    exact hs
  exact TauCeti.coe_inv_of_coe_eq_diagonal hu

/-- If `b` is an eigenbasis of `s` with positive eigenvalues `d`, the conjugation action
`Units.conjLinear ℝ s` has positive eigenbasis `b.matrixBasis` with eigenvalue
`d i / d j` at `(i, j)`. -/
noncomputable def ofMatrixConj (b : Basis ι ℝ (ι → ℝ)) (hd : ∀ i, 0 < d i)
    (he : ∀ i, (s : Matrix ι ι ℝ) *ᵥ b i = d i • b i) :
    PositiveEigenbasis (Units.conjLinear ℝ s) (ι × ι) where
  b := b.matrixBasis
  eigenvalue ij := d ij.1 / d ij.2
  eigenvalue_pos ij := div_pos (hd _) (hd _)
  apply_basis a := by
    let φ := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
    obtain ⟨hs, hi⟩ := toMatrix_eq_diagonal_and_inv b he
    obtain ⟨i, j⟩ := a
    apply φ.injective
    rw [Units.conjLinear_apply, map_mul, map_mul, map_smul]
    have hφ (M : Matrix ι ι ℝ) : φ M = LinearMap.toMatrix b b (Matrix.toLin' M) := rfl
    simp only [hφ, hs, hi, Basis.toMatrix_toLin'_matrixBasis,
      TauCeti.diagonal_mul_single_mul_diagonal, Matrix.smul_single, mul_one, Pi.inv_apply,
      smul_eq_mul, div_eq_mul_inv]

@[simp] theorem ofMatrixConj_b : (ofMatrixConj b hd he).b = b.matrixBasis := (rfl)

@[simp] theorem ofMatrixConj_eigenvalue (a : ι × ι) :
    (ofMatrixConj b hd he).eigenvalue a = d a.1 / d a.2 := (rfl)

end Module.End.PositiveEigenbasis
