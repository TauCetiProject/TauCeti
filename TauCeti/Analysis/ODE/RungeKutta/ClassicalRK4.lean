/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Order.Defect
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The classical fourth-order Runge–Kutta method

`TauCeti.ButcherTableau.rk4` is the explicit four-stage tableau with nodes `(0, 1/2, 1/2, 1)` and
weights `(1/6, 1/3, 1/3, 1/6)`, whose stage `i + 1` evaluates the field at the point reached from
stage `i`. For a field that depends on time only it is Simpson's rule. It satisfies the eight order
conditions through order four, so it has order four; it does not have order five, since Simpson's
rule is not exact for `t ^ 4`: along `y = t ^ 5 / 5` the defect at `t = 0` is `-h ^ 5 / 120`.

## Main declarations

* `TauCeti.ButcherTableau.rk4`: the classical fourth-order tableau.

## Main results

* `TauCeti.ButcherTableau.rk4_stages`, `TauCeti.ButcherTableau.rk4_increment`: the four field
  evaluations of one step, and their combination with the weights.
* `TauCeti.ButcherTableau.rk4_orderConditions`: it satisfies the order conditions through four.
* `TauCeti.ButcherTableau.rk4_hasOrder_iff`: it has order `p` exactly for `p ≤ 4`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Section II.1, Table 1.2, p. 138.
-/

public section

open Function Set
open scoped ContDiff

namespace TauCeti

namespace ButcherTableau

/-- The **classical fourth-order Runge–Kutta** tableau, with nodes `(0, 1/2, 1/2, 1)` and weights
`(1/6, 1/3, 1/3, 1/6)`. -/
noncomputable def rk4 : ButcherTableau 4 :=
  { A := !![0, 0, 0, 0; 1 / 2, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 1, 0],
    b := ![1 / 6, 1 / 3, 1 / 3, 1 / 6], c := ![0, 1 / 2, 1 / 2, 1] }

/-- The stage matrix of the `rk4` tableau. -/
@[simp]
theorem rk4_A : rk4.A = !![0, 0, 0, 0; 1 / 2, 0, 0, 0; 0, 1 / 2, 0, 0; 0, 0, 1, 0] := (rfl)

/-- The weights of the `rk4` tableau. -/
@[simp]
theorem rk4_b : rk4.b = ![1 / 6, 1 / 3, 1 / 3, 1 / 6] := (rfl)

/-- The stage nodes of the `rk4` tableau. -/
@[simp]
theorem rk4_c : rk4.c = ![0, 1 / 2, 1 / 2, 1] := (rfl)

/-- The `rk4` tableau is explicit. -/
theorem rk4_isExplicit : rk4.IsExplicit :=
  isExplicit_iff.mpr (by simp [Fin.forall_fin_succ])

/-- The nodes of the `rk4` tableau are the row sums of its matrix. -/
theorem rk4_c_eq_sum (i : Fin 4) : rk4.c i = ∑ j, rk4.A i j := by
  fin_cases i <;> simp [Fin.sum_univ_four]

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The `rk4` stages evaluate the field at the start of the step, twice at the midpoint and once at
the end, from the second one on at the point reached with the preceding stage. -/
@[simp]
theorem rk4_stages (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    rk4.stages f t u h = ![f t u, f (t + h / 2) (u + (h / 2) • f t u),
      f (t + h / 2) (u + (h / 2) • f (t + h / 2) (u + (h / 2) • f t u)),
      f (t + h) (u + h • f (t + h / 2)
        (u + (h / 2) • f (t + h / 2) (u + (h / 2) • f t u)))] := by
  have hk : rk4.IsStage f t u h ![f t u, f (t + h / 2) (u + (h / 2) • f t u),
        f (t + h / 2) (u + (h / 2) • f (t + h / 2) (u + (h / 2) • f t u)),
        f (t + h) (u + h • f (t + h / 2)
          (u + (h / 2) • f (t + h / 2) (u + (h / 2) • f t u)))] := by
    rw [isStage_iff]
    intro i
    fin_cases i <;> simp [Fin.sum_univ_four, smul_smul, div_eq_inv_mul, mul_comm]
  exact (existsUnique_isStage_of_isExplicit rk4_isExplicit f t u h).unique
    rk4_isExplicit.isStage_stages hk

/-- The `rk4` increment is the combination of the four field evaluations with the weights
`(1/6, 1/3, 1/3, 1/6)`. -/
@[simp]
theorem rk4_increment (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    rk4.increment f t u h =
      (1 / 6 : ℝ) • f t u + (1 / 3 : ℝ) • f (t + h / 2) (u + (h / 2) • f t u) +
        (1 / 3 : ℝ) • f (t + h / 2) (u + (h / 2) • f (t + h / 2) (u + (h / 2) • f t u)) +
        (1 / 6 : ℝ) • f (t + h) (u + h • f (t + h / 2)
          (u + (h / 2) • f (t + h / 2) (u + (h / 2) • f t u))) := by
  simp [increment_def, Fin.sum_univ_four]

end Algebra

/-- The `rk4` tableau satisfies the eight order conditions through order four. -/
theorem rk4_orderConditions : rk4.OrderConditions 4 := by
  rw [orderConditions_four_iff]
  norm_num [Fin.sum_univ_four, Matrix.mulVec, dotProduct]

/-- The defect of the `rk4` method for `y' = t ^ 4 v`, along `y = (t ^ 5 / 5) v` at `t = 0`, is
`-(h ^ 5 / 120) v`. -/
private theorem oneStepDefect_rk4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E)
    (h : ℝ) : oneStepDefect (rk4.increment fun t _ ↦ t ^ 4 • v) (fun t ↦ (t ^ 5 / 5) • v) 0 h =
      (-(h ^ 5 / 120)) • v := by
  simp only [oneStepDefect_def, rk4_increment, smul_smul, ← add_smul, ← sub_smul]
  congr 1
  ring

/-- **The classical Runge–Kutta method has order four and no higher.** -/
theorem rk4_hasOrder_iff {p : ℕ} : rk4.HasOrder p ↔ p ≤ 4 := by
  refine ⟨fun hT ↦ ?_, (rk4_orderConditions.hasOrder le_rfl rk4_isExplicit rk4_c_eq_sum).mono⟩
  by_contra! hp
  let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  obtain ⟨C, hC⟩ := hasOrder_iff.1 (hT.mono (Nat.succ_le_of_lt hp)) 1 (fun t _ ↦ t ^ 4 • v)
    (fun t ↦ (t ^ 5 / 5) • v) 0 1 (by simp only [uncurry_def]; fun_prop) fun t _ ↦ by
      refine (((hasDerivAt_pow 5 t).div_const 5).smul_const v).hasDerivWithinAt.congr_deriv ?_
      norm_num
  have hbd {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) : 1 / 120 ≤ C * h := by
    have := hC 0 h le_rfl h0.le (by simpa using h1)
    rw [oneStepDefect_rk4, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)] at this
    have hv : ‖v‖ = 1 := by simp [v]
    rw [hv, mul_one] at this
    have h5 : 0 < h ^ 5 := by positivity
    exact le_of_mul_le_mul_right (by linarith [pow_succ h 5]) h5
  have hC0 : 0 < C := by linarith [hbd one_pos le_rfl]
  have := hbd (h := min 1 (1 / (240 * C))) (by positivity) (min_le_left _ _)
  have h2 : C * min 1 (1 / (240 * C)) ≤ C * (1 / (240 * C)) := by gcongr; exact min_le_right _ _
  have h3 : C * (1 / (240 * C)) = 1 / 240 := by field_simp
  linarith

end ButcherTableau

end TauCeti
