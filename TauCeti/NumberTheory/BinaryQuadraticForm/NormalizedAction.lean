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
-/

public section

open Matrix Module

namespace TauCeti.BinaryQuadraticForm

variable {R : Type*} [CommRing R]

/-- The normalized pullback of `Q` along `Mᵀ`, scaled by the inverse of `M.det`. -/
noncomputable def normalizedAction (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    BinaryQuadraticForm R :=
  let q : QuadraticMap R (Fin 2 → R) R := Q.a • QuadraticMap.proj (R := R) (0 : Fin 2) 0 +
    Q.b • QuadraticMap.proj (R := R) (0 : Fin 2) 1 + Q.c • QuadraticMap.proj (R := R) (1 : Fin 2) 1
  let t := (M : Matrix (Fin 2) (Fin 2) R)ᵀ.mulVecLin
  (↑(M.det⁻¹) : R) • (q.comp t).toBinaryQuadraticForm (Pi.basisFun R (Fin 2))

/-- Evaluation after normalized change of variables is evaluation at `Mᵀ v`, divided by
`M.det`. -/
@[simp] theorem eval_normalizedAction (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) (x y : R) :
    (Q.normalizedAction M).eval x y =
      (↑(M.det⁻¹) : R) * Q.eval (((M : Matrix (Fin 2) (Fin 2) R)ᵀ *ᵥ ![x, y]) 0)
        (((M : Matrix (Fin 2) (Fin 2) R)ᵀ *ᵥ ![x, y]) 1) := by
  have hv : x • Pi.basisFun R (Fin 2) 0 + y • Pi.basisFun R (Fin 2) 1 = ![x, y] := by
    ext i
    fin_cases i <;> simp [Pi.basisFun_apply]
  rw [normalizedAction, eval_smul', QuadraticMap.eval_toBinaryQuadraticForm, hv, eval_def]
  simp only [QuadraticMap.comp_apply, mulVecLin_apply, add_apply, smul_apply,
    QuadraticMap.proj_apply, smul_eq_mul]
  ring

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

/-- Normalized change of variables by an invertible matrix preserves `Q.discrim`. -/
@[simp] theorem discrim_normalizedAction (Q : BinaryQuadraticForm R) (M : GL (Fin 2) R) :
    (Q.normalizedAction M).discrim = Q.discrim := by
  have hdet : (↑(M.det⁻¹) : R) * (M : Matrix (Fin 2) (Fin 2) R).det = 1 := by
    rw [← GeneralLinearGroup.val_det_apply, Units.inv_mul]
  rw [det_fin_two] at hdet
  rw [normalizedAction, discrim_smul', discrim_def, discrim_def]
  simp only [discrim, QuadraticMap.toBinaryQuadraticForm_a, QuadraticMap.toBinaryQuadraticForm_b,
    QuadraticMap.toBinaryQuadraticForm_c, QuadraticMap.polar, QuadraticMap.comp_apply,
    Pi.basisFun_apply, add_apply, smul_apply, QuadraticMap.proj_apply, smul_eq_mul,
    mulVecLin_apply, mulVec_add, mulVec_single_one, col_apply, transpose_apply, Pi.add_apply]
  linear_combination (Q.b ^ 2 - 4 * Q.a * Q.c) * congr($hdet ^ 2)

end TauCeti.BinaryQuadraticForm
