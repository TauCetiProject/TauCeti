/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.BinaryQuadraticForm.QuadraticMap
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Normalized change of variables for binary quadratic forms

`TauCeti.BinaryQuadraticForm.normalizedAction` pulls back along the transpose of an
invertible matrix and divides by its determinant. It uses `QuadraticMap.toBinaryQuadraticForm`
to read the coefficients of the resulting quadratic map in the standard basis.
The changes compose in matrix multiplication order and preserve the discriminant over any
commutative ring, without a hypothesis on `2`.

## References

Calegari–Geraghty, *Minimal modularity lifting for nonregular symplectic representations*
(2020), §8.2, pp. 56–57 (internal pagination), use `M · Q = (det M)⁻¹ M Q Mᵀ` for the
action on Fourier indices.
-/

public section

open Matrix Module
open scoped MatrixGroups

namespace TauCeti.BinaryQuadraticForm

variable {R : Type*} [CommRing R]

/-- The normalized pullback of `Q` along `Mᵀ`, scaled by the inverse of `M.det`. -/
noncomputable def normalizedAction (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    BinaryQuadraticForm R :=
  let t := (M : Matrix (Fin 2) (Fin 2) R)ᵀ.mulVecLin
  (↑(M.det⁻¹) : R) • (Q.toQuadraticMap.comp t).toBinaryQuadraticForm (Pi.basisFun R (Fin 2))

/-- Evaluation after normalized change of variables is evaluation at `Mᵀ v`, divided by
`M.det`. -/
@[simp] theorem eval_normalizedAction (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) (x y : R) :
    (Q.normalizedAction M).eval x y =
      (↑(M.det⁻¹) : R) * Q.eval (((M : Matrix (Fin 2) (Fin 2) R)ᵀ *ᵥ ![x, y]) 0)
        (((M : Matrix (Fin 2) (Fin 2) R)ᵀ *ᵥ ![x, y]) 1) := by
  have hv : x • Pi.basisFun R (Fin 2) 0 + y • Pi.basisFun R (Fin 2) 1 = ![x, y] := by
    ext i
    fin_cases i <;> simp [Pi.basisFun_apply]
  rw [normalizedAction, eval_smul', QuadraticMap.eval_toBinaryQuadraticForm, hv]
  rw [QuadraticMap.comp_apply, mulVecLin_apply, toQuadraticMap_apply]

/-- The identity matrix fixes every binary quadratic form under normalized change of variables. -/
@[simp] theorem normalizedAction_one (Q : BinaryQuadraticForm R) : Q.normalizedAction 1 = Q := by
  apply eval_injective
  funext x y
  simp only [eval_normalizedAction, map_one, inv_one, Units.val_one, one_mul,
    transpose_one, one_mulVec, cons_val_zero, cons_val_one]

/-- Changing variables first by `N` and then by `M` is the change by `M * N`. -/
theorem normalizedAction_mul (Q : BinaryQuadraticForm R) (M N : GL (Fin 2) R) :
    Q.normalizedAction (M * N) = (Q.normalizedAction N).normalizedAction M := by
  apply eval_injective
  funext x y
  let v := (M : Matrix (Fin 2) (Fin 2) R)ᵀ *ᵥ ![x, y]
  have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
  simp only [eval_normalizedAction, transpose_mul,
    ← mulVec_mulVec, map_mul, _root_.mul_inv_rev, Units.val_mul]
  rw [hv]
  ac_rfl

/-- The `x²` coefficient is the form evaluated on the first row, divided by the determinant. -/
@[simp] theorem normalizedAction_a (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    (Q.normalizedAction M).a = (↑(M.det⁻¹) : R) *
      (Q.a * M 0 0 ^ 2 + Q.b * M 0 0 * M 0 1 + Q.c * M 0 1 ^ 2) := by
  rw [← eval_one_zero, eval_normalizedAction]
  simp [mulVec, dotProduct, Fin.sum_univ_two, eval_def]

/-- The `y²` coefficient is the form evaluated on the second row, divided by the determinant. -/
@[simp] theorem normalizedAction_c (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    (Q.normalizedAction M).c = (↑(M.det⁻¹) : R) *
      (Q.a * M 1 0 ^ 2 + Q.b * M 1 0 * M 1 1 + Q.c * M 1 1 ^ 2) := by
  rw [← eval_zero_one, eval_normalizedAction]
  simp [mulVec, dotProduct, Fin.sum_univ_two, eval_def]

/-- The `xy` coefficient is the polar form on the two rows, divided by the determinant. -/
@[simp] theorem normalizedAction_b (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    (Q.normalizedAction M).b = (↑(M.det⁻¹) : R) *
      (2 * Q.a * M 0 0 * M 1 0 +
        Q.b * (M 0 0 * M 1 1 + M 0 1 * M 1 0) +
        2 * Q.c * M 0 1 * M 1 1) := by
  have h := Q.eval_normalizedAction M 1 1
  rw [eval_def (Q.normalizedAction M)] at h
  simp only [one_pow, mul_one, normalizedAction_a, normalizedAction_c, eval_def, mulVec,
    dotProduct, Fin.sum_univ_two, transpose_apply, cons_val_zero, cons_val_one] at h
  linear_combination h

/-- On determinant-one matrices, normalized change of variables is the existing action by
the inverse transpose. -/
theorem normalizedAction_coe_specialLinearGroup (Q : BinaryQuadraticForm R) (γ : SL(2, R)) :
    Q.normalizedAction (γ : GL (Fin 2) R) = (SpecialLinearGroup.transpose γ)⁻¹ • Q := by
  apply eval_injective
  funext x y
  simp [eval_normalizedAction, eval_smul, mulVec, dotProduct, Fin.sum_univ_two,
    SpecialLinearGroup.coe_transpose, adjugate_fin_two, sub_eq_add_neg]

/-- After extending scalars, normalized change of variables by a determinant-one matrix acts
by the image of its inverse transpose. -/
theorem normalizedAction_mapGL {S : Type*} [CommRing S] [Algebra R S]
    (Q : BinaryQuadraticForm S) (γ : SL(2, R)) :
    Q.normalizedAction (SpecialLinearGroup.mapGL S γ) =
      SpecialLinearGroup.map (algebraMap R S) γ.transpose⁻¹ • Q := by
  have hGL : SpecialLinearGroup.mapGL S γ =
      (SpecialLinearGroup.map (algebraMap R S) γ : GL (Fin 2) S) := by
    apply GeneralLinearGroup.ext
    intro i j
    simp only [SpecialLinearGroup.mapGL_coe_matrix, SpecialLinearGroup.coe_GL_coe_matrix]
  have htranspose : (SpecialLinearGroup.map (algebraMap R S) γ).transpose =
      SpecialLinearGroup.map (algebraMap R S) γ.transpose := by
    apply Subtype.ext
    simp only [SpecialLinearGroup.coe_transpose, SpecialLinearGroup.map_apply_coe,
      Matrix.transpose_map]
  rw [hGL, normalizedAction_coe_specialLinearGroup, htranspose, map_inv]

/-- Normalized change of variables by an invertible matrix preserves `Q.discrim`. -/
@[simp] theorem discrim_normalizedAction (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    (Q.normalizedAction M).discrim = Q.discrim := by
  have hdet : (↑(M.det⁻¹) : R) * (M : Matrix (Fin 2) (Fin 2) R).det = 1 := by
    rw [← GeneralLinearGroup.val_det_apply, Units.inv_mul]
  rw [det_fin_two] at hdet
  simp only [discrim_def, discrim, normalizedAction_a, normalizedAction_b, normalizedAction_c]
  linear_combination (Q.b ^ 2 - 4 * Q.a * Q.c) * congr($hdet ^ 2)

end TauCeti.BinaryQuadraticForm
