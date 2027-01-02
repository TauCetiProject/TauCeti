/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.TwoPoint
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef

/-!
# Examples: Pick's interpolation theorem

For the points `0`, `1 / 2` and the values `0`, `w` the Pick matrix is positive semidefinite exactly
when `‖w‖ ≤ 1 / 2`, which is Schwarz's lemma:

* for `w = 1 / 2` the matrix is singular and the identity is the only interpolant;
* for `w = 1 / 4` it is positive definite, and `z / 2` and `z ^ 2` are two interpolants;
* for `w = 3 / 5` it is not positive semidefinite, and there is no interpolant.

The uniqueness criterion needs distinct points, and it needs the points to lie in the disc; both are
shown by examples.

Positive Pick kernels are tested at all finite families of points, and two points do not suffice:
for the conjugation `z ↦ conj z`, which is not holomorphic, every Pick matrix at two points of the
disc is positive semidefinite, but the one at `0`, `1 / 2`, `i / 2` has determinant `-4 / 17`.
-/

public section

open Matrix Metric Set ComplexConjugate Complex
open scoped ComplexOrder

namespace TauCeti

/-- The points `0`, `1 / 2` lie in the open unit disc. -/
private lemma norm_zero_half_lt_one : ∀ i, ‖(![0, 1 / 2] : Fin 2 → ℂ) i‖ < 1 := by
  norm_num [Fin.forall_fin_two]

/-- The function `z / 2` is a Schur function. -/
private lemma isSchurFunction_div_two : IsSchurFunction fun z ↦ z / 2 :=
  isSchurFunction_id.mul (IsSchurFunction.const (c := 2⁻¹) (by norm_num))

-- At one point of the disc the criterion is `‖w‖ ≤ 1`.
example {z w : ℂ} (hz : ‖z‖ < 1) : (pickMatrix ![z] ![w]).PosSemidef ↔ ‖w‖ ≤ 1 :=
  ⟨fun h ↦ norm_le_one_of_posSemidef_pickMatrix h (i := 0) hz, fun hw ↦
    (exists_isSchurFunction_interpolating_iff (by simpa) _).mp
      ⟨fun _ ↦ w, IsSchurFunction.const hw, by simp⟩⟩

/-! ### The points `0` and `1 / 2` -/

/-- For the points `0`, `1 / 2` and the values `0`, `w` the criterion is `‖w‖ ≤ 1 / 2`. -/
theorem posSemidef_pickMatrix_zero_half_iff (w : ℂ) :
    (pickMatrix ![0, 1 / 2] ![0, w]).PosSemidef ↔ ‖w‖ ≤ 1 / 2 := by
  rw [posSemidef_pickMatrix_fin_two_iff norm_zero_half_lt_one]
  simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one, norm_zero,
    pseudoHyperbolicExpr_zero_left, norm_div, norm_one, Complex.norm_two]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨zero_le_one, by linarith⟩, h⟩⟩

/-- For the points `0`, `1 / 2` and the values `0`, `w` the Pick matrix is positive definite exactly
when `‖w‖ < 1 / 2`. -/
theorem posDef_pickMatrix_zero_half_iff (w : ℂ) :
    (pickMatrix ![0, 1 / 2] ![0, w]).PosDef ↔ ‖w‖ < 1 / 2 := by
  rw [posDef_pickMatrix_fin_two_iff norm_zero_half_lt_one]
  simp only [Fin.forall_fin_two, cons_val_zero, cons_val_one, norm_zero,
    pseudoHyperbolicExpr_zero_left, norm_div, norm_one, Complex.norm_two]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨zero_lt_one, by linarith⟩, h⟩⟩

-- For the value `1 / 2` the matrix is singular, and the identity is the only interpolant: this is
-- the case of equality in Schwarz's lemma.
example : (pickMatrix ![0, 1 / 2] ![0, 1 / 2]).PosSemidef ∧
    ∀ f, IsSchurFunction f → f 0 = 0 → f (1 / 2) = 1 / 2 → EqOn f (fun z ↦ z) (ball 0 1) := by
  refine ⟨(posSemidef_pickMatrix_zero_half_iff _).mpr (by simp), fun f hf h₀ h₁ ↦ ?_⟩
  refine (interpolant_unique_iff_not_posDef norm_zero_half_lt_one (by simp [Function.Injective,
    Fin.forall_fin_two]) ![0, 1 / 2]).mpr ?_ f _ hf isSchurFunction_id ?_ ?_
  · rw [posDef_pickMatrix_zero_half_iff]
    simp
  · simpa [Fin.forall_fin_two, h₀] using h₁
  · simp

-- For the value `1 / 4` the matrix is positive definite, and `z / 2` and `z ^ 2` both interpolate.
example : (pickMatrix ![0, 1 / 2] ![0, 1 / 4]).PosDef :=
  (posDef_pickMatrix_zero_half_iff _).mpr (by norm_num)

example : (IsSchurFunction (fun z ↦ z / 2) ∧
      ∀ i, (![0, 1 / 2] : Fin 2 → ℂ) i / 2 = (![0, 1 / 4] : Fin 2 → ℂ) i) ∧
    (IsSchurFunction (fun z ↦ z ^ 2) ∧
      ∀ i, (![0, 1 / 2] : Fin 2 → ℂ) i ^ 2 = (![0, 1 / 4] : Fin 2 → ℂ) i) ∧
    ¬EqOn (fun z : ℂ ↦ z / 2) (fun z ↦ z ^ 2) (ball 0 1) := by
  refine ⟨⟨isSchurFunction_div_two, by norm_num [Fin.forall_fin_two]⟩,
    ⟨(isSchurFunction_id.mul isSchurFunction_id).congr fun z _ ↦ (sq z).symm,
      by norm_num [Fin.forall_fin_two]⟩, fun h ↦ ?_⟩
  have := h (x := 1 / 4) (by rw [mem_ball_zero_iff]; norm_num)
  norm_num at this

-- For the value `3 / 5` the matrix is not positive semidefinite, and there is no interpolant.
example : ¬∃ f, IsSchurFunction f ∧ f 0 = 0 ∧ f (1 / 2) = 3 / 5 := by
  intro ⟨f, hf, h₀, h₁⟩
  have h := (exists_isSchurFunction_interpolating_iff norm_zero_half_lt_one ![0, 3 / 5]).mp
    ⟨f, hf, by simpa [Fin.forall_fin_two, h₀] using h₁⟩
  rw [posSemidef_pickMatrix_zero_half_iff] at h
  norm_num at h

/-! ### Repeated points and points outside the disc -/

-- A repeated point with two different values has no interpolant.
example : ¬(pickMatrix ![0, 0] ![0, 1 / 2]).PosSemidef := fun h ↦ by
  have := eq_of_posSemidef_pickMatrix h (i := 0) (j := 1) (by simp) rfl
  norm_num at this

-- Uniqueness needs distinct points: for the point `0` taken twice with the value `0`, the Pick
-- matrix is not positive definite, and `0` and `z / 2` both interpolate.
example : ¬(pickMatrix ![0, 0] ![0, 0]).PosDef ∧ IsSchurFunction (fun _ ↦ 0) ∧
    IsSchurFunction (fun z ↦ z / 2) ∧ (0 : ℂ) / 2 = 0 ∧
    ¬EqOn (fun _ : ℂ ↦ (0 : ℂ)) (fun z ↦ z / 2) (ball 0 1) := by
  refine ⟨fun h ↦ ?_, IsSchurFunction.const (by simp), isSchurFunction_div_two, zero_div 2,
    fun h ↦ ?_⟩
  · simpa using ((posDef_pickMatrix_fin_two_iff (by simp) _).mp h).2
  · have := h (x := 1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
    norm_num at this

-- Uniqueness needs points of the disc: for the point `2` and the value `0` the Pick matrix is
-- `[-1 / 3]`, which is not positive definite, and `0` and `(z - 2) / 4` both vanish at `2`.
example : ¬(pickMatrix ![2] ![0]).PosDef ∧ IsSchurFunction (fun _ ↦ 0) ∧
    IsSchurFunction (fun z ↦ (z - 2) / 4) ∧ ((2 : ℂ) - 2) / 4 = 0 ∧
    ¬EqOn (fun _ : ℂ ↦ (0 : ℂ)) (fun z ↦ (z - 2) / 4) (ball 0 1) := by
  refine ⟨fun h ↦ ?_, IsSchurFunction.const (by simp),
    ⟨DifferentiableOn.div_const (by fun_prop) 4, fun z hz ↦ ?_⟩, by simp, fun h ↦ ?_⟩
  · have := h.diag_pos (i := 0)
    rw [pickMatrix_apply_self, Complex.zero_lt_real] at this
    norm_num at this
  · rw [mem_ball_zero_iff] at hz
    rw [mem_closedBall_zero_iff, norm_div, div_le_one (by simp)]
    exact (norm_sub_le _ _).trans (by norm_num; linarith)
  · have := h (mem_ball_self one_pos)
    norm_num at this

/-! ### Positive Pick kernels -/

-- For `2 z` one point suffices: the Pick matrix at `3 / 4` is not positive semidefinite.
example : ¬(pickMatrix ![3 / 4] ![2 * (3 / 4)]).PosSemidef := fun h ↦ by
  have := norm_le_one_of_posSemidef_pickMatrix h (i := 0) (by norm_num)
  norm_num at this

-- For the conjugation two points do not suffice: every Pick matrix at two points of the disc is
-- positive semidefinite.
example {z : Fin 2 → ℂ} (hz : ∀ i, ‖z i‖ < 1) : (pickMatrix z (conj ∘ z)).PosSemidef :=
  (posSemidef_pickMatrix_fin_two_iff hz _).mpr
    ⟨fun i ↦ by simpa using (hz i).le, (pseudoHyperbolicExpr_conj _ _).le⟩

/-- The Pick matrix of the conjugation at `0`, `1 / 2`, `i / 2` has determinant `-4 / 17`. -/
theorem det_pickMatrix_conj_zero_half_I_div_two :
    (pickMatrix ![0, 1 / 2, I / 2] (conj ∘ ![0, 1 / 2, I / 2])).det = -4 / 17 := by
  have h : (1 + I / 4) * (1 - I / 4) = 17 / 16 := by linear_combination -(1 / 16 : ℂ) * I_sq
  have h₁ : (1 - I / 4) / (1 + I / 4) = 15 / 17 - 8 / 17 * I := by
    rw [div_eq_iff (left_ne_zero_of_mul (h.trans_ne (by norm_num)))]
    linear_combination (2 / 17 : ℂ) * I_sq
  have h₂ : (1 + I / 4) / (1 - I / 4) = 15 / 17 + 8 / 17 * I := by
    rw [div_eq_iff (right_ne_zero_of_mul (h.trans_ne (by norm_num)))]
    linear_combination (2 / 17 : ℂ) * I_sq
  have hdiag (i : Fin 3) : pickMatrix ![0, 1 / 2, I / 2] (conj ∘ ![0, 1 / 2, I / 2]) i i = 1 := by
    have hi : ‖(![0, 1 / 2, I / 2] : Fin 3 → ℂ) i‖ < 1 := by fin_cases i <;> norm_num
    rw [pickMatrix_apply_self, Function.comp_apply, norm_conj,
      div_self (one_sub_sq_norm_pos_of_norm_lt_one hi).ne', ofReal_one]
  have hP : pickMatrix ![0, 1 / 2, I / 2] (conj ∘ ![0, 1 / 2, I / 2]) =
      !![1, 1, 1; 1, 1, (1 - I / 4) / (1 + I / 4); 1, (1 + I / 4) / (1 - I / 4), 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact hdiag _ | simp [map_ofNat]
    all_goals ring_nf
  rw [hP, h₁, h₂, det_fin_three]
  simp
  linear_combination (64 / 289 : ℂ) * I_sq

-- At the three points `0`, `1 / 2`, `i / 2` the Pick matrix of the conjugation is not positive
-- semidefinite.
example : ¬(pickMatrix ![0, 1 / 2, I / 2] (conj ∘ ![0, 1 / 2, I / 2])).PosSemidef := fun h ↦ by
  have := h.det_nonneg
  rw [det_pickMatrix_conj_zero_half_I_div_two,
    show (-4 / 17 : ℂ) = ((-4 / 17 : ℝ) : ℂ) by norm_num, Complex.zero_le_real] at this
  norm_num at this

end TauCeti
