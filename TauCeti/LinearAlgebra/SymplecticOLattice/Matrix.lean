/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.LinearAlgebra.SymplecticOLattice.Basic

/-!
# Matrices of a symplectic `O`-lattice in a basis

A `ℤ`-basis `b` of a symplectic `O`-lattice `L` turns its two structures into matrices: the
integral pairing has a Gram matrix (`SymplecticOLattice.gramMatrix`), and the elements of `O` act
by a set of matrices (`SymplecticOLattice.actionMatrices`). With `P` the matrix of the vectors of a
second basis `b'` in the basis `b`, the Gram matrix in `b'` is `Pᵀ C P` and the action matrices in
`b'` are the `P⁻¹ s P`.

## Main declarations

* `SymplecticOLattice.gramMatrix` and `SymplecticOLattice.actionMatrices`.
* `SymplecticOLattice.exists_eq_smul_one_of_mem_actionMatrices`: for `O = ℤ` the action matrices
  are scalar.
* `SymplecticOLattice.transpose_toMatrixGL_mul_gramMatrix_mul_toMatrixGL` and
  `SymplecticOLattice.mem_actionMatrices_iff_toMatrixGL_mul_mul_inv_mem`: change of basis.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.SymplecticOLattice

variable {O V ι : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]
  [Fintype ι] [DecidableEq ι] (L : SymplecticOLattice O V) (b : Module.Basis ι ℤ L.lattice)

/-- The Gram matrix of the integral pairing. -/
def gramMatrix : Matrix ι ι ℤ := LinearMap.BilinForm.toMatrix b L.integralPairing

theorem gramMatrix_def : L.gramMatrix b = LinearMap.BilinForm.toMatrix b L.integralPairing :=
  (rfl)

@[simp]
theorem gramMatrix_apply (i j : ι) : L.gramMatrix b i j = L.integralPairing (b i) (b j) :=
  LinearMap.BilinForm.toMatrix_apply ..

/-- The matrices of the elements of the order acting on the lattice. -/
def actionMatrices : Set (Matrix ι ι ℤ) :=
  Set.range fun a : O ↦ LinearMap.toMatrix b b (DistribSMul.toLinearMap ℤ L.lattice a)

theorem mem_actionMatrices_iff {s : Matrix ι ι ℤ} :
    s ∈ L.actionMatrices b ↔
      ∃ a : O, LinearMap.toMatrix b b (DistribSMul.toLinearMap ℤ L.lattice a) = s :=
  Iff.rfl

/-- Integers in the order act by scalar matrices. -/
@[simp]
theorem toMatrix_toLinearMap_intCast (a : ℤ) :
    LinearMap.toMatrix b b (DistribSMul.toLinearMap ℤ L.lattice (a : O)) = a • 1 := by
  have h : DistribSMul.toLinearMap ℤ L.lattice (a : O) = a • LinearMap.id :=
    LinearMap.ext fun x ↦ Int.cast_smul_eq_zsmul O a x
  rw [h, map_zsmul, LinearMap.toMatrix_id]

/-- For `O = ℤ` the matrices of the order are scalar. -/
theorem exists_eq_smul_one_of_mem_actionMatrices {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : SymplecticOLattice ℤ V) (b : Module.Basis ι ℤ L.lattice) {s : Matrix ι ι ℤ}
    (hs : s ∈ L.actionMatrices b) : ∃ a : ℤ, s = a • 1 := by
  obtain ⟨a, rfl⟩ := (L.mem_actionMatrices_iff b).mp hs
  exact ⟨a, L.toMatrix_toLinearMap_intCast b a⟩

/-! ### Change of basis -/

variable (b' : Module.Basis ι ℤ L.lattice)

/-- The Gram matrix in the basis `b'` is congruent to that in `b` by the change-of-basis matrix, the
matrix of the identity from `b'` to `b`. -/
theorem transpose_toMatrixGL_mul_gramMatrix_mul_toMatrixGL :
    ((LinearEquiv.refl ℤ L.lattice).toMatrixGL b' b : Matrix ι ι ℤ)ᵀ * L.gramMatrix b *
      (LinearEquiv.refl ℤ L.lattice).toMatrixGL b' b = L.gramMatrix b' := by
  rw [LinearEquiv.coe_toMatrixGL, LinearEquiv.refl_toLinearMap,
    LinearMap.toMatrix_id_eq_basis_toMatrix, gramMatrix_def, gramMatrix_def,
    LinearMap.BilinForm.toMatrix_mul_basis_toMatrix]

/-- The action matrices in the bases `b` and `b'` are conjugate by the change-of-basis matrix. -/
theorem mem_actionMatrices_iff_toMatrixGL_mul_mul_inv_mem (s : Matrix ι ι ℤ) :
    s ∈ L.actionMatrices b' ↔
      ((LinearEquiv.refl ℤ L.lattice).toMatrixGL b' b : Matrix ι ι ℤ) * s *
          (((LinearEquiv.refl ℤ L.lattice).toMatrixGL b' b)⁻¹ : GL ι ℤ) ∈
        L.actionMatrices b := by
  have h (f : L.lattice →ₗ[ℤ] L.lattice) :
      ((LinearEquiv.refl ℤ L.lattice).toMatrixGL b' b : Matrix ι ι ℤ) *
          LinearMap.toMatrix b' b' f * (((LinearEquiv.refl ℤ L.lattice).toMatrixGL b' b)⁻¹ :
            GL ι ℤ) =
        LinearMap.toMatrix b b f := by
    simp only [LinearEquiv.inv_toMatrixGL, LinearEquiv.refl_symm, LinearEquiv.coe_toMatrixGL,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id_eq_basis_toMatrix]
    rw [basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  simp only [mem_actionMatrices_iff, ← h, Units.mul_left_inj, Units.mul_right_inj]

end TauCeti.SymplecticOLattice
