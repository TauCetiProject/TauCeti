/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Analysis.CStarAlgebra.Graded.Basic

/-!
# The pinned matrix model of the complex Clifford algebra `Cl₂`

The OperatorKTheory roadmap (K5.1) pins `Cl₂ → M₂(ℂ)` by `e₁ ↦ [[0, 1], [1, 0]]` and
`e₂ ↦ [[0, i], [-i, 0]]`, graded by conjugation with `diag(1, -1)`. These examples check its
Checks: `e₁² = e₂² = 1`, `e₁ e₂ = diag(-i, i) = -e₂ e₁`, both generators are self-adjoint and odd
for the inner grading `TauCeti.StarGrading.ofSelfAdjointUnitary` of `diag(1, -1)`; the even-to-odd
block of `s e₂ + t e₁` is `t - i s = -i z` for `z = s + i t`, while that of `s e₁ + t e₂` is
`s - i t`, the conjugate of `z`; and the sign adapter `p q + (p + q) r = q r + p (q + r)` holds
modulo two.
-/

public section

noncomputable section

open Complex Matrix

namespace TauCeti.Clifford₂

/-- The first pinned Clifford generator `e₁ = [[0, 1], [1, 0]]`. -/
def e₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The second pinned Clifford generator `e₂ = [[0, i], [-i, 0]]`. -/
def e₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, I; -I, 0]

/-- The grading operator `diag(1, -1)`. -/
def gradingOp : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem gradingOp_mul_self : gradingOp * gradingOp = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gradingOp, Matrix.mul_apply, Fin.sum_univ_two]

theorem isSelfAdjoint_gradingOp : IsSelfAdjoint gradingOp := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gradingOp, Matrix.star_apply]

theorem gradingOp_mem_unitary : gradingOp ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [Unitary.mem_iff, isSelfAdjoint_gradingOp.star_eq, and_self]
  exact gradingOp_mul_self

/-- The grading of `M₂(ℂ)` by conjugation with `diag(1, -1)`. -/
def grading : StarGrading (Matrix (Fin 2) (Fin 2) ℂ) :=
  StarGrading.ofSelfAdjointUnitary ⟨gradingOp, gradingOp_mem_unitary⟩ isSelfAdjoint_gradingOp

example : e₁ * e₁ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₁, Matrix.mul_apply, Fin.sum_univ_two]

example : e₂ * e₂ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₂, Matrix.mul_apply, Fin.sum_univ_two]

example : e₁ * e₂ = !![-I, 0; 0, I] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₁, e₂, Matrix.mul_apply, Fin.sum_univ_two]

example : e₁ * e₂ = -(e₂ * e₁) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₁, e₂, Matrix.mul_apply, Fin.sum_univ_two]

example : IsSelfAdjoint e₁ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₁, Matrix.star_apply]

example : IsSelfAdjoint e₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [e₂, Matrix.star_apply]

example : e₁ ∈ grading.odd := by
  rw [StarGrading.mem_odd, grading, StarGrading.ofSelfAdjointUnitary_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e₁, gradingOp, Matrix.mul_apply, Fin.sum_univ_two]

example : e₂ ∈ grading.odd := by
  rw [StarGrading.mem_odd, grading, StarGrading.ofSelfAdjointUnitary_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e₂, gradingOp, Matrix.mul_apply, Fin.sum_univ_two]

example : gradingOp ∈ grading.even := by
  rw [StarGrading.mem_even, grading, StarGrading.ofSelfAdjointUnitary_apply, gradingOp_mul_self,
    one_mul]

/-- The even-to-odd block of `s e₂ + t e₁` is `t - i s = -i (s + i t)`. -/
example (s t : ℂ) : (s • e₂ + t • e₁) 1 0 = t - I * s ∧ t - I * s = -I * (s + I * t) := by
  refine ⟨by simp [e₁, e₂]; ring, ?_⟩
  rw [show -I * (s + I * t) = -(I * s) - (I * I) * t by ring, I_mul_I]
  ring

/-- The even-to-odd block of `s e₁ + t e₂` is `s - i t`, the conjugate of `s + i t` for real
`s, t`. -/
example (s t : ℝ) : ((s : ℂ) • e₁ + (t : ℂ) • e₂) 1 0 = starRingEnd ℂ (s + I * t) := by
  simp [e₁, e₂, map_add, map_mul, conj_ofReal]
  ring

/-- The sign adapter of the period reduction is coherent: `p q + (p + q) r = q r + p (q + r)`
modulo two. -/
example : ∀ p q r : ZMod 2, p * q + (p + q) * r = q * r + p * (q + r) := by decide

end TauCeti.Clifford₂
