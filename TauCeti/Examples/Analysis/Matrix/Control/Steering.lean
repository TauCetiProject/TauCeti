/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Control.GramianSteering
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Normed.Algebra.NilpotentExponential.Basic
import TauCeti.Analysis.ODE.Inhomogeneous
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Steering the double integrator and a diagonal system

For the double integrator, acceleration is the input. The finite-time Gramian
is invertible at every positive time. Its inverse gives an affine acceleration
that takes the initial position one and velocity zero to rest at the origin
in one unit of time. Constant accelerations cannot do this.

In contrast, for a diagonal system driven only on its first coordinate, the
second coordinate contributes a zero row and column to the Gramian at every time.
-/

open Matrix NormedSpace

namespace TauCeti.DoubleIntegrator

/-- Under free motion with velocity `v`, position increases by `s v` in time `s`. -/
public theorem exp_smul_eq (s : ℝ) :
    exp (s • !![(0 : ℝ), 1; 0, 0]) = !![1, s; 0, 1] := by
  rw [exp_eq_one_add_of_sq_eq_zero ℝ]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [smul_pow]
    suffices !![(0 : ℝ), 1; 0, 0] ^ 2 = 0 by rw [this, smul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Gramian is the moment matrix of the two functions `s` and `1`. -/
public theorem ctrbGramian_eq (t : ℝ) :
    ctrbGramian !![0, 1; 0, 0] !![0; 1] t =
      !![t ^ 3 / 3, t ^ 2 / 2; t ^ 2 / 2, t] := by
  ext i j
  rw [ctrbGramian_apply]
  simp only [← transpose_smul, exp_transpose, exp_smul_eq, Matrix.mul_apply, transpose_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_two, ← sq, integral_pow, integral_id]

/-- The determinant vanishes to order four at time zero. -/
public theorem det_ctrbGramian (t : ℝ) :
    (ctrbGramian !![0, 1; 0, 0] !![0; 1] t).det = t ^ 4 / 12 := by
  rw [ctrbGramian_eq, det_fin_two]
  simp
  ring

/-- Acceleration controls both position and velocity. -/
public theorem isControllable : IsControllable !![(0 : ℝ), 1; 0, 0] !![0; 1] := by
  rw [← posDef_ctrbGramian_iff _ _ zero_lt_one,
    (ctrbGramian_spec _ _ zero_le_one).1.posDef_iff_det_ne_zero, det_ctrbGramian]
  norm_num

/-- Even this controllable system has a degenerate Gramian at time zero. -/
example : ¬(ctrbGramian !![0, 1; 0, 0] !![0; 1] 0).PosDef := by
  rw [(ctrbGramian_spec _ _ le_rfl).1.posDef_iff_det_ne_zero, det_ctrbGramian]
  norm_num

/-- The inverse Gramian for unit time. -/
public theorem inv_ctrbGramian_one :
    (ctrbGramian !![0, 1; 0, 0] !![0; 1] 1)⁻¹ = !![12, -6; -6, 4] := by
  rw [ctrbGramian_eq]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- The Gramian input for the transfer from `(1, 0)` to zero is the ramp `12s - 6`. -/
public theorem gramianInput_eq (s : ℝ) :
    let A := !![(0 : ℝ), 1; 0, 0]
    let B := !![(0 : ℝ); 1]
    let v := (ctrbGramian A B 1)⁻¹ *ᵥ (0 - exp ((1 : ℝ) • A) *ᵥ ![1, 0])
    gramianInput A B 1 v s = ![12 * s - 6] := by
  dsimp only
  rw [gramianInput_apply, inv_ctrbGramian_one, ← transpose_smul, exp_transpose,
    exp_smul_eq, exp_smul_eq]
  ext i
  fin_cases i
  simp [mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Position and velocity under acceleration `a s + b`, starting at rest at position one. -/
public theorem eq_of_affine_input {a b : ℝ} {x : ℝ → Fin 2 → ℝ} (hx : x 0 = ![1, 0])
    (hd : ∀ s, HasDerivAt x (!![0, 1; 0, 0] *ᵥ x s + !![0; 1] *ᵥ ![a * s + b]) s)
    (s : ℝ) :
    x s = ![1 + b * s ^ 2 / 2 + a * s ^ 3 / 6, b * s + a * s ^ 2 / 2] := by
  let A := !![(0 : ℝ), 1; 0, 0]
  let f (t : ℝ) := !![(0 : ℝ); 1] *ᵥ ![a * t + b]
  have hf : Continuous f := by
    apply continuous_const.matrix_mulVec
    refine continuous_pi fun i ↦ ?_
    simp only [cons_val_fin_one]
    fun_prop
  have hu := A.mulVecCLM.existsUnique_hasDerivAt_add hf ![1, 0] 0
  simp only [mulVecCLM_apply] at hu
  let y (t : ℝ) := ![1 + b * t ^ 2 / 2 + a * t ^ 3 / 6, b * t + a * t ^ 2 / 2]
  suffices x = y from congrFun this s
  refine hu.unique ⟨hx, hd⟩ ⟨by simp [y], fun t ↦ hasDerivAt_pi.mpr ?_⟩
  intro i
  fin_cases i
  · convert ((((hasDerivAt_pow 2 t).const_mul b).div_const 2).const_add 1).add
      (((hasDerivAt_pow 3 t).const_mul a).div_const 6) using 1
    · ext r
      simp [y]
    · simp [A, f, y]
      ring
  · convert ((hasDerivAt_id' t).const_mul b).add
      (((hasDerivAt_pow 2 t).const_mul a).div_const 2) using 1
    · ext r
      simp [y]
    · simp [A, f, y]
      ring

/-- The ramp from the inverse Gramian steers `(1, 0)` to rest at the origin in unit time.
The two coordinates give the position and velocity along the entire trajectory. -/
public theorem steer_to_zero :
    let x (s : ℝ) := ![1 - 3 * s ^ 2 + 2 * s ^ 3, 6 * s ^ 2 - 6 * s]
    x 0 = ![1, 0] ∧
      (∀ s, HasDerivAt x (!![0, 1; 0, 0] *ᵥ x s + !![0; 1] *ᵥ ![12 * s - 6]) s) ∧
      x 1 = 0 := by
  intro x
  obtain ⟨y, hy, hd, hy₁⟩ :=
    (isControllable.existsUnique_steer_gramianInput zero_lt_one ![1, 0] 0).exists
  simp only [gramianInput_eq] at hd
  have he : y = x := by
    funext s
    rw [eq_of_affine_input (a := 12) (b := -6) hy (by simpa only [sub_eq_add_neg] using hd)]
    ext i
    fin_cases i <;> simp [x] <;> ring
  rw [← he]
  exact ⟨hy, hd, hy₁⟩

/-- A constant acceleration gives an endpoint on the line `(1 + c/2, c)`,
which misses the origin. -/
public theorem endpoint_of_const_input {c : ℝ} {x : ℝ → Fin 2 → ℝ} (hx : x 0 = ![1, 0])
    (hd : ∀ s, HasDerivAt x (!![0, 1; 0, 0] *ᵥ x s + !![0; 1] *ᵥ ![c]) s) :
    x 1 = ![1 + c / 2, c] ∧ x 1 ≠ 0 := by
  have h : x 1 = ![1 + c / 2, c] := by
    simpa using eq_of_affine_input (a := 0) (b := c) hx (by simpa using hd) 1
  refine ⟨h, fun hz ↦ ?_⟩
  have hc : c = 0 := by simpa [h] using congrFun hz 1
  simpa [h, hc] using congrFun hz 0

end TauCeti.DoubleIntegrator

namespace TauCeti

/-- With input only along the first coordinate, the Gramian of `diag(1, 2)` has a
zero second row and column. -/
public theorem ctrbGramian_diagonal_one_two (t : ℝ) :
    ctrbGramian (diagonal ![1, 2]) !![1; 0] t =
      diagonal ![(Real.exp (2 * t) - 1) / 2, 0] := by
  ext i j
  rw [ctrbGramian_apply]
  simp only [diagonal_transpose, ← diagonal_smul, exp_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.diagonal_apply,
      ← Real.exp_eq_exp_ℝ, ← Real.exp_add, ← two_mul, integral_exp_mul (by norm_num : (2 : ℝ) ≠ 0)]

/-- No input in the first coordinate can control the second mode. -/
example : ¬IsControllable (diagonal ![(1 : ℝ), 2]) !![1; 0] := by
  rw [← posDef_ctrbGramian_iff _ _ zero_lt_one,
    (ctrbGramian_spec _ _ zero_le_one).1.posDef_iff_det_ne_zero, ctrbGramian_diagonal_one_two]
  simp

end TauCeti
