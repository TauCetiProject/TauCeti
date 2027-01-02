/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.SplitQuadraticForm.Basic
public import TauCeti.LinearAlgebra.Matrix.Signature
public import TauCeti.RepresentationTheory.Quiver.E8.EulerForm

/-!
# Split quadratic forms over the integers

Examples of nonsingular split forms over `ℤ` with `ε = +1`, showing what nonsingularity of a split
form asks: the form `ψ = (1)` is not nonsingular, since its symmetrization is `(2)`, while the
Euler matrix `I - A` of the `E₈` quiver, the upper triangular half of the `E₈` Cartan matrix, is a
nonsingular form with symmetrization `E₈`. The hyperbolic forms have signature zero.

## Main definitions

* `TauCeti.SplitQuadraticForm.e8`: the `E₈` form.

## Main results

* `TauCeti.SplitQuadraticForm.ψ_ne_one`: `(1)` is not the matrix of a nonsingular form.
* `TauCeti.SplitQuadraticForm.e8_ψ_apply`: the entries of the `E₈` form.
* `TauCeti.SplitQuadraticForm.signature_hyperbolic`: the hyperbolic forms have signature zero.

## References

* C. T. C. Wall, *Surgery on Compact Manifolds*, second edition (1999), §13A.
-/

public section

noncomputable section

open Matrix

namespace TauCeti.SplitQuadraticForm

/-- The matrix `(1)` is not the matrix of a nonsingular split `(+1)`-quadratic form over `ℤ`: its
symmetrization `(2)` is not invertible. -/
theorem ψ_ne_one {X : Decoration ℤ} (F : SplitQuadraticForm ℤ 1 X 1) : F.ψ ≠ !![1] := by
  intro h
  have hdet := Matrix.isUnits_det_units F.symmetrization
  rw [F.coe_symmetrization, h, det_fin_one] at hdet
  simp [Int.isUnit_iff] at hdet

/-- The **`E₈` form**: the Euler matrix `I - A` of the `E₈` quiver, with arrows from smaller to
larger nodes. It is upper triangular with diagonal entries `1`, and its symmetrization is the Cartan
matrix of type `E₈`. -/
def e8 : SplitQuadraticForm ℤ 1 (Decoration.h ℤ) 8 where
  ψ := ((eulerForm Quiver.E8).toMatrix (Pi.basisFun ℤ Quiver.E8)).submatrix
    Quiver.E8.vertexEquiv Quiver.E8.vertexEquiv
  symmetrization :=
    ((Matrix.isUnit_iff_isUnit_det (CartanMatrix.E 8)).2 <| by
      rw [CartanMatrix.E₈_det]
      exact isUnit_one).unit
  coe_symmetrization := by
    rw [IsUnit.unit_spec, Units.val_one, one_smul, conjTranspose_eq_transpose_of_trivial,
      Quiver.E8.submatrix_toMatrix_eulerForm_add_transpose]
  symmetrization_mem := by
    rw [Decoration.mem_simpleGL_iff, Decoration.carrier_h]
    exact Subgroup.mem_top _

/-- The matrix of the `E₈` form is the Euler matrix of the `E₈` quiver. -/
theorem e8_ψ : e8.ψ = ((eulerForm Quiver.E8).toMatrix (Pi.basisFun ℤ Quiver.E8)).submatrix
    Quiver.E8.vertexEquiv Quiver.E8.vertexEquiv :=
  (rfl)

/-- The entries of the matrix of the `E₈` form: it is the upper triangular half of the `E₈` Cartan
matrix, with diagonal entries `1`. -/
theorem e8_ψ_apply (i j : Fin 8) :
    e8.ψ i j = if i < j then CartanMatrix.E 8 i j else if i = j then 1 else 0 := by
  rw [e8_ψ, Quiver.E8.submatrix_toMatrix_eulerForm, CartanMatrix.E_eight_eq]
  fin_cases i <;> fin_cases j <;> decide

/-- The matrix of the `E₈` form is upper triangular. -/
theorem blockTriangular_e8_ψ : e8.ψ.BlockTriangular id := by
  intro i j (h : j < i)
  simp [e8_ψ_apply, h.not_gt, h.ne']

/-- The symmetrization of the `E₈` form is the Cartan matrix of type `E₈`. -/
@[simp]
theorem coe_e8_symmetrization :
    (e8.symmetrization : Matrix (Fin 8) (Fin 8) ℤ) = CartanMatrix.E 8 :=
  IsUnit.unit_spec _

/-- The hyperbolic form of rank `2r` has signature zero. -/
theorem signature_hyperbolic (X : Decoration ℤ) (r : ℕ) :
    Matrix.signature (((hyperbolic ℤ 1 X r).symmetrization :
      Matrix (Fin (r + r)) (Fin (r + r)) ℤ).map (Int.cast : ℤ → ℚ)) = 0 := by
  let N : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℚ := fromBlocks 0 1 1 0
  have hN : ((hyperbolic ℤ 1 X r).symmetrization : Matrix (Fin (r + r)) (Fin (r + r)) ℤ).map
      (Int.cast : ℤ → ℚ) = N.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [coe_hyperbolic_symmetrization, ← submatrix_map, fromBlocks_map]
    congr 1
    simp [N]
  -- Congruence by `P = (1 0; 0 -1)` negates `N = (0 1; 1 0)`, so `σ(N) = σ(-N) = -σ(N)`.
  let P : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℚ := fromBlocks 1 0 0 (-1)
  have hP : IsUnit P.det := isUnit_det_of_right_inverse (B := P) (by simp [P, fromBlocks_multiply])
  have h := signature_congr hP N
  rw [show P * N * Pᵀ = -N by simp [P, N, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_neg], signature_neg] at h
  rw [hN, signature_submatrix_equiv_self]
  omega

end TauCeti.SplitQuadraticForm
