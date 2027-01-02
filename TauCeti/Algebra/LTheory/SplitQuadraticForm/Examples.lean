/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LTheory.SplitQuadraticForm.Basic
public import TauCeti.LinearAlgebra.Matrix.Signature
public import TauCeti.RepresentationTheory.Quiver.E8.EulerForm
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.EuclideanDomain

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
matrix of type `E₈`. This matrix has determinant one, so it is elementary over `ℤ` and hence
`X`-simple for every decoration `X`. -/
def e8 (X : Decoration ℤ) : SplitQuadraticForm ℤ 1 X 8 where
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
    refine X.elementarySubgroup_le_simpleGL ?_
    rw [elementarySubgroup_eq_ker_det_of_euclideanDomain, MonoidHom.mem_ker]
    exact Units.ext <| by
      rw [GeneralLinearGroup.val_det_apply, IsUnit.unit_spec, CartanMatrix.E₈_det, Units.val_one]

/-- The matrix of the `E₈` form is the Euler matrix of the `E₈` quiver. -/
theorem e8_ψ {X : Decoration ℤ} :
    (e8 X).ψ = ((eulerForm Quiver.E8).toMatrix (Pi.basisFun ℤ Quiver.E8)).submatrix
      Quiver.E8.vertexEquiv Quiver.E8.vertexEquiv :=
  (rfl)

/-- The entries of the matrix of the `E₈` form: it is the upper triangular half of the `E₈` Cartan
matrix, with diagonal entries `1`. -/
theorem e8_ψ_apply {X : Decoration ℤ} (i j : Fin 8) :
    (e8 X).ψ i j = if i < j then CartanMatrix.E 8 i j else if i = j then 1 else 0 := by
  rw [e8_ψ, Quiver.E8.submatrix_toMatrix_eulerForm, CartanMatrix.E_eight_eq]
  fin_cases i <;> fin_cases j <;> decide

/-- The matrix of the `E₈` form is upper triangular. -/
theorem blockTriangular_e8_ψ {X : Decoration ℤ} : (e8 X).ψ.BlockTriangular id := by
  intro i j (h : j < i)
  simp [e8_ψ_apply, h.not_gt, h.ne']

/-- The symmetrization of the `E₈` form is the Cartan matrix of type `E₈`. -/
@[simp]
theorem coe_e8_symmetrization {X : Decoration ℤ} :
    ((e8 X).symmetrization : Matrix (Fin 8) (Fin 8) ℤ) = CartanMatrix.E 8 :=
  IsUnit.unit_spec _

/-- The hyperbolic form of rank `2r` has signature zero. -/
theorem signature_hyperbolic (X : Decoration ℤ) (r : ℕ) :
    Matrix.signature (((hyperbolic ℤ 1 X r).symmetrization :
      Matrix (Fin (r + r)) (Fin (r + r)) ℤ).map (Int.cast : ℤ → ℚ)) = 0 := by
  rw [coe_hyperbolic_symmetrization, ← submatrix_map, signature_submatrix_equiv_self,
    fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
  exact signature_fromBlocks_zero₁₁_zero₂₂ _ _

end TauCeti.SplitQuadraticForm
