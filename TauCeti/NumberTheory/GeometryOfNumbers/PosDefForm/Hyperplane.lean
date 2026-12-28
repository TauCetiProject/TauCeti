/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Dual
public import TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Minimum

/-!
# Hyperplane sections of positive definite forms

Restricting a form to the coordinate hyperplane perpendicular to the `i`-th *dual* basis
vector deletes row and column `i` of its matrix. The determinant of the restriction
is the corresponding cofactor, hence the determinant of the original form times the squared
length of that dual vector. A nonzero integral vector in the section is still a nonzero
integral vector of the original lattice.

For Mordell's inequality one wants the smallest such determinant. By
`TauCeti.PosDefForm.exists_actGL_val_zero_zero_eq_minimum` applied to the dual, we can
choose a basis whose first dual vector is minimal. The resulting section has determinant
`det A · min A⁻¹` and, in positive section rank, minimum at least `min A`.

## Main results

* `TauCeti.PosDefForm.pairing_hyperplaneSection` and `TauCeti.PosDefForm.eval_hyperplaneSection`
  describe the restriction `TauCeti.PosDefForm.hyperplaneSection` by inserting a zero at
  coordinate `i`.
* `TauCeti.PosDefForm.minimum_le_minimum_hyperplaneSection` compares minima in positive section
  rank.
* `TauCeti.PosDefForm.det_hyperplaneSection` computes the determinant in any section rank.
* `TauCeti.PosDefForm.exists_minimum_le_and_det_eq_mul_minimum_dual` gives the section bound
  used for Mordell's inequality in
  `TauCeti.NumberTheory.GeometryOfNumbers.PosDefForm.Hermite.Constant`.

## References

* J. Martinet, *Perfect Lattices in Euclidean Spaces*, Springer, 2003, §2.3.
-/

public section

open Matrix

namespace TauCeti.PosDefForm

variable {n : ℕ} (A : PosDefForm (n + 1)) (i : Fin (n + 1))

/-- The restriction of `A` to the hyperplane where coordinate `i` vanishes. -/
def hyperplaneSection : PosDefForm n :=
  ⟨A.val.submatrix i.succAbove i.succAbove, A.prop.submatrix Fin.succAbove_right_injective⟩

@[simp]
theorem coe_hyperplaneSection :
    (A.hyperplaneSection i).val = A.val.submatrix i.succAbove i.succAbove :=
  (rfl)

/-- The restricted pairing is the original pairing with zeros inserted at coordinate `i`. -/
@[simp low]
theorem pairing_hyperplaneSection (x y : Fin n → ℝ) :
    (A.hyperplaneSection i).pairing x y = A.pairing (i.insertNth 0 x) (i.insertNth 0 y) := by
  simp [pairing_apply, dotProduct, mulVec, Fin.sum_univ_succAbove _ i]

/-- The value of the restriction at `x` is the value of the original form at `x` with a zero
inserted at coordinate `i`. -/
theorem eval_hyperplaneSection (x : Fin n → ℝ) :
    (A.hyperplaneSection i).eval x = A.eval (i.insertNth 0 x) := by
  rw [← pairing_self, pairing_hyperplaneSection, pairing_self]

/-- A coordinate hyperplane section of positive rank cannot decrease the minimum. -/
theorem minimum_le_minimum_hyperplaneSection [NeZero n] :
    A.minimum ≤ (A.hyperplaneSection i).minimum := by
  refine (A.hyperplaneSection i).le_minimum_iff.2 fun x hx ↦ ?_
  have h : (i.insertNth 0 x : Fin (n + 1) → ℤ) ≠ 0 := fun h ↦
    hx (funext fun j ↦ by simpa using congrFun h (i.succAbove j))
  have hcast : intCast (i.insertNth 0 x : Fin (n + 1) → ℤ) = i.insertNth 0 (intCast x) := by
    ext j
    cases j using i.succAboveCases <;> simp
  simpa only [eval_hyperplaneSection, hcast] using A.minimum_le_eval h

/-- The determinant of the section is `det A` times the `i`-th diagonal entry of the dual. -/
theorem det_hyperplaneSection :
    (A.hyperplaneSection i).val.det = A.val.det * A.dual.val i i := by
  simp [Matrix.inv_def, Ring.inverse_eq_inv, adjugate_fin_succ_eq_det_submatrix,
    mul_inv_cancel_left₀ A.prop.det_pos.ne']

/-- In rank at least two there is a form of rank one less with minimum at least `min A`
and determinant `det A · min A⁻¹`. -/
theorem exists_minimum_le_and_det_eq_mul_minimum_dual [NeZero n] :
    ∃ B : PosDefForm n, A.minimum ≤ B.minimum ∧ B.val.det = A.val.det * A.dual.minimum := by
  obtain ⟨U, hU⟩ := A.dual.exists_actGL_val_zero_zero_eq_minimum
  -- Take the section in the basis dual to the one just chosen.
  refine ⟨(actGL U A.dual).dual.hyperplaneSection 0, ?_, ?_⟩
  · simpa only [dual_actGL, dual_dual, minimum_actGL] using
      (actGL U A.dual).dual.minimum_le_minimum_hyperplaneSection 0
  · simp only [det_hyperplaneSection, dual_dual, hU, det_dual, det_actGL, inv_inv]

end TauCeti.PosDefForm
