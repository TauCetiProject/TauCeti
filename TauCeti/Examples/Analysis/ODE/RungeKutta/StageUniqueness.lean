/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Analysis.ODE.RungeKutta.AlgebraicStability

/-!
# Sharp inverse bounds for two-stage Runge–Kutta methods

The uniqueness criterion of `TauCeti.ButcherTableau.isStage_unique` depends on the diagonal
weights used to test the inverse stage matrix. For the two-stage Radau IIA method, the
quadrature weights give the sharp lower bound `1`, while equal weights give the negative
bound `2 - √17 / 2`. The two-stage Gauss method has sharp lower bound `0` for equal weights.

For uniqueness on real inner product spaces we choose weights that cancel the mixed terms.
Weights `(9, 1)` give `h μ < 3 / 2` for Radau IIA and `(2 + √3, 2 - √3)` give `h μ < 3` for
Gauss. These conditions suffice for uniqueness when the step is nonnegative.
Compare K. Dekker, *On the iteration error in algebraically stable Runge–Kutta methods*
(1982), Lemma 4.2 and the following remark, for the dissipative case.
-/

public section

namespace TauCeti.Examples.ButcherTableau

open TauCeti TauCeti.ButcherTableau
open scoped Matrix InnerProductSpace

private theorem radauIIA_left_inverse :
    !![3 / 2, 1 / 2; -9 / 2, 5 / 2] * radauIIA.A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Inverse stage matrix of the two-stage Radau IIA method. -/
theorem radauIIA_A_inv : radauIIA.A⁻¹ = !![3 / 2, 1 / 2; -9 / 2, 5 / 2] :=
  Matrix.inv_eq_left_inv radauIIA_left_inverse

/-- With the Radau IIA quadrature weights the best lower bound is one. -/
theorem radauIIA_A_inv_weighted_lowerBound_iff {α : ℝ} :
    (∀ ξ : Fin 2 → ℝ, α * (∑ i, radauIIA.b i * ξ i ^ 2) ≤
      ∑ i, ∑ j, (radauIIA.b i * radauIIA.A⁻¹ i j) * ξ i * ξ j) ↔ α ≤ 1 := by
  rw [radauIIA_A_inv, radauIIA_b]
  constructor
  · intro h
    have h₁ := h 1
    norm_num [Fin.sum_univ_two] at h₁
    linarith
  · intro h ξ
    refine (mul_le_mul_of_nonneg_right h ?_).trans ?_
    · norm_num [Fin.sum_univ_two]
      positivity
    · norm_num [Fin.sum_univ_two]
      linarith [sq_nonneg (ξ 0 - ξ 1)]

/-- Equal weights give a strictly negative best lower bound for Radau IIA. -/
theorem radauIIA_A_inv_lowerBound_iff {α : ℝ} :
    (∀ ξ : Fin 2 → ℝ, α * (∑ i, ξ i ^ 2) ≤
      ∑ i, ∑ j, radauIIA.A⁻¹ i j * ξ i * ξ j) ↔ α ≤ 2 - Real.sqrt 17 / 2 := by
  rw [radauIIA_A_inv]
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 17 - 1 := by nlinarith [Real.sqrt_nonneg 17]
  constructor
  · intro h
    -- A lowest eigenvector of the symmetric part of the inverse.
    have hv := h ![4, Real.sqrt 17 - 1]
    norm_num [Fin.sum_univ_two] at hv
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (16 + (Real.sqrt 17 - 1) ^ 2))
    linear_combination hv + (Real.sqrt 17 - 1) / 2 * hs
  · intro h ξ
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    norm_num [Fin.sum_univ_two]
    apply le_of_mul_le_mul_left _ hp
    linear_combination (sq_nonneg ((Real.sqrt 17 - 1) * ξ 0 - 4 * ξ 1)) / 2 -
      (ξ 1) ^ 2 / 2 * hs

/-- The two-stage Gauss tableau, with the smaller node first. -/
noncomputable def gaussTwo : ButcherTableau 2 :=
  ⟨!![1 / 4, 1 / 4 - Real.sqrt 3 / 6; 1 / 4 + Real.sqrt 3 / 6, 1 / 4],
    ![1 / 2, 1 / 2], ![1 / 2 - Real.sqrt 3 / 6, 1 / 2 + Real.sqrt 3 / 6]⟩

/-- Stage matrix of the two-stage Gauss method. -/
@[simp] theorem gaussTwo_A : gaussTwo.A =
    !![1 / 4, 1 / 4 - Real.sqrt 3 / 6; 1 / 4 + Real.sqrt 3 / 6, 1 / 4] := (rfl)

/-- Quadrature weights of the two-stage Gauss method. -/
@[simp] theorem gaussTwo_b : gaussTwo.b = ![1 / 2, 1 / 2] := (rfl)

/-- Nodes of the two-stage Gauss method. -/
@[simp] theorem gaussTwo_c :
    gaussTwo.c = ![1 / 2 - Real.sqrt 3 / 6, 1 / 2 + Real.sqrt 3 / 6] := (rfl)

private theorem gaussTwo_left_inverse :
    !![3, -3 + 2 * Real.sqrt 3; -3 - 2 * Real.sqrt 3, 3] * gaussTwo.A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Inverse stage matrix of the two-stage Gauss method. -/
theorem gaussTwo_A_inv :
    gaussTwo.A⁻¹ = !![3, -3 + 2 * Real.sqrt 3; -3 - 2 * Real.sqrt 3, 3] :=
  Matrix.inv_eq_left_inv gaussTwo_left_inverse

/-- With equal weights, `α` is a lower bound for the Gauss inverse form iff `α ≤ 0`.
For positive steps these weights give uniqueness via the criterion only when `μ < 0`. -/
theorem gaussTwo_A_inv_lowerBound_iff {α : ℝ} :
    (∀ ξ : Fin 2 → ℝ, α * (∑ i, ξ i ^ 2) ≤
      ∑ i, ∑ j, gaussTwo.A⁻¹ i j * ξ i * ξ j) ↔ α ≤ 0 := by
  rw [gaussTwo_A_inv]
  constructor
  · intro h
    have h₁ := h 1
    norm_num [Fin.sum_univ_two] at h₁
    linarith
  · intro h ξ
    refine (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans ?_
    norm_num [Fin.sum_univ_two]
    linarith [sq_nonneg (ξ 0 - ξ 1)]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {f : ℝ → F → F} {t h μ : ℝ} {y : F} {k k' : Fin 2 → F}

/-- Two Radau IIA stage vectors agree for a one-sided Lipschitz field at the stage times
when the nonnegative step satisfies `h μ < 3 / 2`. -/
theorem radauIIA_isStage_unique
    (hf : ∀ i, ∀ u v, ⟪f (t + radauIIA.c i * h) u - f (t + radauIIA.c i * h) v,
      u - v⟫_ℝ ≤ μ * ‖u - v‖ ^ 2)
    (hh : 0 ≤ h) (hgap : h * μ < 3 / 2)
    (hk : radauIIA.IsStage f t y h k) (hk' : radauIIA.IsStage f t y h k') : k = k' := by
  refine radauIIA.isStage_unique (Matrix.isUnit_det_of_left_inverse radauIIA_left_inverse)
    (d := ![9, 1]) ?_ ?_ (fun i ↦ hf i _ _) hh hgap hk hk'
  · intro i
    fin_cases i <;> norm_num
  · intro ξ
    rw [radauIIA_A_inv]
    norm_num [Fin.sum_univ_two]
    linarith [sq_nonneg (ξ 1)]

/-- Two Gauss stage vectors agree for a one-sided Lipschitz field at the stage times
when the nonnegative step satisfies `h μ < 3`. -/
theorem gaussTwo_isStage_unique
    (hf : ∀ i, ∀ u v, ⟪f (t + gaussTwo.c i * h) u - f (t + gaussTwo.c i * h) v,
      u - v⟫_ℝ ≤ μ * ‖u - v‖ ^ 2)
    (hh : 0 ≤ h) (hgap : h * μ < 3)
    (hk : gaussTwo.IsStage f t y h k) (hk' : gaussTwo.IsStage f t y h k') : k = k' := by
  refine gaussTwo.isStage_unique (Matrix.isUnit_det_of_left_inverse gaussTwo_left_inverse)
    (d := ![2 + Real.sqrt 3, 2 - Real.sqrt 3]) ?_ ?_ (fun i ↦ hf i _ _) hh hgap hk hk'
  · intro i
    fin_cases i <;> norm_num
    · positivity
    · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · intro ξ
    rw [gaussTwo_A_inv]
    norm_num [Fin.sum_univ_two]
    linear_combination -4 * ξ 0 * ξ 1 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

end TauCeti.Examples.ButcherTableau
