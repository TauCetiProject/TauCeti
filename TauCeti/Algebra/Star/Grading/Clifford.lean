/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.Algebra.Star.Grading.Basic

/-!
# The matrix model of the complex Clifford algebra `Cl₂`

We define two matrices `e₁ = [[0, 1], [1, 0]]` and `e₂ = [[0, i], [-i, 0]]` in `M₂(ℂ)`, which
satisfy the relations of the complex Clifford algebra `Cl₂` on two generators, together with the
grading operator `diag(1, -1)`, a self-adjoint unitary, and the inner grading of `M₂(ℂ)` by
conjugation with it. We prove the Clifford relations `e₁² = e₂² = 1` and `e₁ e₂ = -e₂ e₁`,
compute `e₁ e₂ = diag(-i, i)`, and show that both matrices are self-adjoint and odd while
`diag(1, -1)` is even. No algebra map out of `CliffordAlgebra` is constructed here.

## Main declarations

* `TauCeti.Clifford₂.e₁`, `e₂`: the two generators, as `2 × 2` complex matrices.
* `TauCeti.Clifford₂.gradingOp`: the grading operator `diag(1, -1)`.
* `TauCeti.Clifford₂.grading`: the inner grading of `M₂(ℂ)` by `diag(1, -1)`.
* `TauCeti.Clifford₂.e₁_mul_self`, `e₂_mul_self`, `e₁_mul_e₂`, `e₁_mul_e₂_eq_neg`: the Clifford
  relations; `e₁_mem_odd`, `e₂_mem_odd`: the generators are odd.

## References

* Bruce Blackadar, *K-Theory for Operator Algebras*, Examples 14.1.2.
-/

public section

noncomputable section

open Complex Matrix

namespace TauCeti.Clifford₂

/-- The first Clifford generator `e₁ = [[0, 1], [1, 0]]`. -/
def e₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The second Clifford generator `e₂ = [[0, i], [-i, 0]]`. -/
def e₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, I; -I, 0]

/-- The grading operator `diag(1, -1)`. -/
def gradingOp : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem e₁_def : e₁ = !![0, 1; 1, 0] := (rfl)

theorem e₂_def : e₂ = !![0, I; -I, 0] := (rfl)

theorem gradingOp_def : gradingOp = !![1, 0; 0, -1] := (rfl)

@[simp] theorem gradingOp_mul_self : gradingOp * gradingOp = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gradingOp, Matrix.mul_apply, Fin.sum_univ_two]

theorem isSelfAdjoint_gradingOp : IsSelfAdjoint gradingOp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gradingOp, Matrix.star_apply]

theorem gradingOp_mem_unitary : gradingOp ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Unitary.mem_iff, isSelfAdjoint_gradingOp.star_eq, and_self]
  exact gradingOp_mul_self

/-- The grading of `M₂(ℂ)` by conjugation with `diag(1, -1)`. -/
def grading : StarGrading (Matrix (Fin 2) (Fin 2) ℂ) :=
  StarGrading.ofSelfAdjointUnitary ⟨gradingOp, gradingOp_mem_unitary⟩ isSelfAdjoint_gradingOp

@[simp] theorem grading_apply (a : Matrix (Fin 2) (Fin 2) ℂ) :
    grading a = gradingOp * a * gradingOp :=
  StarGrading.ofSelfAdjointUnitary_apply _ _ a

@[simp] theorem e₁_mul_self : e₁ * e₁ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₁, Matrix.mul_apply, Fin.sum_univ_two]

@[simp] theorem e₂_mul_self : e₂ * e₂ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₂, Matrix.mul_apply, Fin.sum_univ_two]

theorem e₁_mul_e₂ : e₁ * e₂ = !![-I, 0; 0, I] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₁, e₂, Matrix.mul_apply, Fin.sum_univ_two]

/-- The generators anticommute. -/
theorem e₁_mul_e₂_eq_neg : e₁ * e₂ = -(e₂ * e₁) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₁, e₂, Matrix.mul_apply, Fin.sum_univ_two]

theorem isSelfAdjoint_e₁ : IsSelfAdjoint e₁ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₁, Matrix.star_apply]

theorem isSelfAdjoint_e₂ : IsSelfAdjoint e₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₂, Matrix.star_apply]

theorem e₁_mem_odd : e₁ ∈ grading.odd := by
  rw [grading, StarGrading.mem_odd_ofSelfAdjointUnitary_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e₁, gradingOp, Matrix.mul_apply, Fin.sum_univ_two]

theorem e₂_mem_odd : e₂ ∈ grading.odd := by
  rw [grading, StarGrading.mem_odd_ofSelfAdjointUnitary_iff]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e₂, gradingOp, Matrix.mul_apply, Fin.sum_univ_two]

theorem gradingOp_mem_even : gradingOp ∈ grading.even :=
  StarGrading.coe_mem_even_ofSelfAdjointUnitary _ _

end TauCeti.Clifford₂
