/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.RungeKutta.Solvability
import Mathlib.Tactic.Module
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Calculus.Taylor.LinearInterpolation

/-!
# The implicit midpoint method

The implicit midpoint method is the one-stage Runge–Kutta method with tableau `A = (1/2)`,
`b = (1)`, `c = (1/2)`. Its increment `Φ` solves `Φ = f (t + h/2) (y + (h/2) • Φ)`, so its step
`z = y + h • Φ` solves `z = y + h • f (t + h/2) ((1/2) • (y + z))`: the field is evaluated at the
midpoint of the step, at the average of the old and the new value. The absolute row sum of its
matrix is `1/2`, so on a complete space the stage equation has exactly one solution for
`|h| L < 2` when `f` is `L`-Lipschitz in the state, and the increment is then Lipschitz in the
state with constant `L / (1 - |h| L / 2)`.

This file bounds the defect of the method along a solution `y` of `y' = f (t, y)` on `[a, b]`.
Write `y' r = f r (y r)`, and suppose that `y'` is `M₂`-Lipschitz on `[a, b]` and has a derivative
`y₂` within `[a, b]` which is `M₃`-Lipschitz. The defect `e` is the midpoint rule residual, at most
`M₃ h³ / 24`, plus `h` times the difference of the field at `y (t + h/2)` and at the numerical
midpoint value; these differ by the midpoint interpolation residual, at most `M₂ h² / 8`, plus
`e / 2`. Solving for `‖e‖` gives the bound `(M₃ / 24 + L M₂ / 8) h³ / (1 - h L / 2)` for
`h L < 2`, and the convergence theorem turns it into a global error bound of order `hmax²`.

## Main declarations

* `TauCeti.implicitMidpoint`: the implicit midpoint tableau.

## Main results

* `TauCeti.implicitMidpoint_increment_eq` and `TauCeti.implicitMidpoint_step_eq`: the equations
  solved by the increment and by the step of the method.
* `TauCeti.implicitMidpoint_existsUnique_isStage`: for `|h| L < 2` the stage equation has exactly
  one solution.
* `TauCeti.implicitMidpoint_defect_le`: the defect is at most
  `(M₃ / 24 + L M₂ / 8) h³ / (1 - h L / 2)`.
* `TauCeti.implicitMidpoint_error_le`: on a mesh with steps in `[0, hmax]`, `hmax L < 2`, the
  global error is at most
  `gronwallBound ‖y a - y₀‖ (L / (1 - hmax L / 2))
    ((M₃ / 24 + L M₂ / 8) hmax² / (1 - hmax L / 2)) (t_n - a)`.

## References

* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Section II.7, for the implicit midpoint rule as a
  Runge–Kutta method.
* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 2.4, for the midpoint rule and its truncation error.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

/-- The **implicit midpoint** tableau `A = (1/2)`, `b = (1)`, `c = (1/2)`. -/
noncomputable def implicitMidpoint : ButcherTableau 1 := ⟨!![1 / 2], ![1], ![1 / 2]⟩

/-- The stage matrix of the implicit midpoint tableau. -/
@[simp]
theorem implicitMidpoint_A : implicitMidpoint.A = !![1 / 2] := (rfl)

/-- The weight of the implicit midpoint tableau. -/
@[simp]
theorem implicitMidpoint_b : implicitMidpoint.b = ![1] := (rfl)

/-- The node of the implicit midpoint tableau. -/
@[simp]
theorem implicitMidpoint_c : implicitMidpoint.c = ![1 / 2] := (rfl)

section Tableau

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : ℝ → E → E} {t h : ℝ} {u : E}

/-- The stage equation of the implicit midpoint tableau is `k = f (t + h/2) (u + (h/2) • k)`. -/
theorem implicitMidpoint_isStage_iff {k : Fin 1 → E} :
    implicitMidpoint.IsStage f t u h k ↔ k 0 = f (t + h / 2) (u + (h / 2) • k 0) := by
  simp only [ButcherTableau.isStage_iff, Fin.forall_fin_one, implicitMidpoint_A, implicitMidpoint_c,
    Matrix.cons_val_zero, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton,
    Fin.default_eq_zero, smul_smul, one_div_mul_eq_div, mul_one_div]

/-- If the stage equation of the implicit midpoint tableau has exactly one solution, the
increment `Φ` solves `Φ = f (t + h/2) (u + (h/2) • Φ)`. -/
theorem implicitMidpoint_increment_eq (hk : ∃! k, implicitMidpoint.IsStage f t u h k) :
    implicitMidpoint.increment f t u h =
      f (t + h / 2) (u + (h / 2) • implicitMidpoint.increment f t u h) := by
  have hs := implicitMidpoint_isStage_iff.mp (ButcherTableau.isStage_stages hk)
  simpa [ButcherTableau.increment_def] using hs

/-- If the stage equation of the implicit midpoint tableau has exactly one solution, the step
`z = u + h • Φ` solves the implicit midpoint equation `z = u + h • f (t + h/2) ((1/2) • (u + z))`.
-/
theorem implicitMidpoint_step_eq (hk : ∃! k, implicitMidpoint.IsStage f t u h k) :
    u + h • implicitMidpoint.increment f t u h =
      u + h • f (t + h / 2) ((1 / 2 : ℝ) • (u + (u + h • implicitMidpoint.increment f t u h))) := by
  have hmid : (1 / 2 : ℝ) • (u + (u + h • implicitMidpoint.increment f t u h)) =
      u + (h / 2) • implicitMidpoint.increment f t u h := by
    module
  rw [hmid, ← implicitMidpoint_increment_eq hk]

end Tableau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {L : ℝ≥0}

/-- The absolute row sum of the matrix of the implicit midpoint tableau is `1/2`. -/
theorem implicitMidpoint_sum_abs_A_le (i : Fin 1) : ∑ j, |implicitMidpoint.A i j| ≤ 1 / 2 := by
  simp [Fin.fin_one_eq_zero i]

/-- On a complete space, if `f` is `L`-Lipschitz in the state and `|h| L < 2`, the stage equation
of the implicit midpoint tableau has exactly one solution. -/
theorem implicitMidpoint_existsUnique_isStage [CompleteSpace E] (hf : ∀ r, LipschitzWith L (f r))
    {h : ℝ} (hhL : |h| * L < 2) (t : ℝ) (u : E) : ∃! k, implicitMidpoint.IsStage f t u h k :=
  ButcherTableau.existsUnique_isStage implicitMidpoint_sum_abs_A_le hf (by linarith) t u

/-- **The defect of the implicit midpoint method.** On a complete space, let `y` solve
`y' = f (t, y)` on `[a, b]`, let `f` be `L`-Lipschitz in the state, let `y'` be `M₂`-Lipschitz on
`[a, b]` and let `y'` have a derivative `y₂` within `[a, b]` which is `M₃`-Lipschitz there. For
`a ≤ t`, `0 ≤ h`, `t + h ≤ b` and `h L < 2`, the defect of the implicit midpoint method is at most
`(M₃ / 24 + L M₂ / 8) h³ / (1 - h L / 2)`. -/
theorem implicitMidpoint_defect_le [CompleteSpace E] {y y₂ : ℝ → E} {a b t h : ℝ}
    {M₂ M₃ : ℝ≥0} (hy : IsIntegralCurveOn y f (Icc a b)) (hf : ∀ r, LipschitzWith L (f r))
    (hM₂ : LipschitzOnWith M₂ (fun r ↦ f r (y r)) (Icc a b))
    (hy₂ : ∀ r ∈ Icc a b, HasDerivWithinAt (fun r ↦ f r (y r)) (y₂ r) (Icc a b) r)
    (hM₃ : LipschitzOnWith M₃ y₂ (Icc a b)) (ht : a ≤ t) (hh : 0 ≤ h) (hth : t + h ≤ b)
    (hL : h * L < 2) :
    ‖oneStepDefect (implicitMidpoint.increment f) y t h‖ ≤
      (M₃ / 24 + L * M₂ / 8) * h ^ 3 / (1 - h * L / 2) := by
  have hinc := implicitMidpoint_increment_eq
    (implicitMidpoint_existsUnique_isStage hf (by rwa [abs_of_nonneg hh]) t (y t))
  have hR := norm_sub_sub_smul_apply_add_half_le_of_lipschitzOnWith (fun r hr ↦ hy r hr) hy₂ hM₃
    ht hh hth
  have hP := norm_sub_half_smul_add_le_of_lipschitzOnWith (fun r hr ↦ hy r hr) hM₂ ht hh hth
  set D := oneStepDefect (implicitMidpoint.increment f) y t h with hD
  set P := y (t + h / 2) - (1 / 2 : ℝ) • (y t + y (t + h)) with hP_def
  set c := t + h / 2
  -- The numerical midpoint value `y t + (h/2) • Φ` is `y c - (P + D / 2)`, so the defect is the
  -- midpoint rule residual plus `h` times the difference of the field at `y c` and at
  -- `y c - (P + D / 2)`.
  have hnum :
      y c - (P + (1 / 2 : ℝ) • D) = y t + (h / 2) • implicitMidpoint.increment f t (y t) h := by
    rw [hD, hP_def, oneStepDefect_def]
    module
  have heq : D = (y (t + h) - y t - h • f c (y c)) +
      h • (f c (y c) - f c (y c - (P + (1 / 2 : ℝ) • D))) := by
    rw [hnum, ← hinc, hD, oneStepDefect_def]
    module
  have hlip : ‖f c (y c) - f c (y c - (P + (1 / 2 : ℝ) • D))‖ ≤ L * (M₂ * h ^ 2 / 8 + ‖D‖ / 2) := by
    refine ((hf c).norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    rw [sub_sub_cancel]
    refine (norm_add_le _ _).trans (add_le_add hP (le_of_eq ?_))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hle : ‖D‖ ≤ M₃ * h ^ 3 / 24 + h * (L * (M₂ * h ^ 2 / 8 + ‖D‖ / 2)) := by
    calc ‖D‖ = ‖(y (t + h) - y t - h • f c (y c)) +
          h • (f c (y c) - f c (y c - (P + (1 / 2 : ℝ) • D)))‖ := congrArg _ heq
      _ ≤ M₃ * h ^ 3 / 24 + h * (L * (M₂ * h ^ 2 / 8 + ‖D‖ / 2)) := by
        refine (norm_add_le _ _).trans (add_le_add hR ?_)
        rw [norm_smul, Real.norm_of_nonneg hh]
        gcongr
  exact le_div_of_le_add_mul (c := h * L / 2) (by linarith) (hle.trans_eq (by ring))

/-- **The global error of the implicit midpoint method.** On a complete space, let `y` solve
`y' = f (t, y)` on `[a, b]`, let `f` be `L`-Lipschitz in the state, let `y'` be `M₂`-Lipschitz on
`[a, b]` and let `y'` have an `M₃`-Lipschitz derivative `y₂` within `[a, b]`. On every mesh from
`a` with steps in `[0, hmax]`, `hmax L < 2`, and last node `t_N ≤ b`, the numerical solution from
`y₀` satisfies, for `n ≤ N`,
`‖y (t_n) - Y n‖ ≤ gronwallBound ‖y a - y₀‖ (L / (1 - hmax L / 2))
((M₃ / 24 + L M₂ / 8) hmax² / (1 - hmax L / 2)) (t_n - a)`. -/
theorem implicitMidpoint_error_le [CompleteSpace E] {y y₂ : ℝ → E} {a b : ℝ} {M₂ M₃ : ℝ≥0}
    (hy : IsIntegralCurveOn y f (Icc a b)) (hf : ∀ r, LipschitzWith L (f r))
    (hM₂ : LipschitzOnWith M₂ (fun r ↦ f r (y r)) (Icc a b))
    (hy₂ : ∀ r ∈ Icc a b, HasDerivWithinAt (fun r ↦ f r (y r)) (y₂ r) (Icc a b) r)
    (hM₃ : LipschitzOnWith M₃ y₂ (Icc a b)) (y₀ : E) {h : ℕ → ℝ} {hmax : ℝ} {N n : ℕ}
    (hsmall : hmax * L < 2) (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hb : meshNode a h N ≤ b)
    (hn : n ≤ N) :
    ‖y (meshNode a h n) - oneStepSeq (implicitMidpoint.increment f) a h y₀ n‖ ≤
      gronwallBound ‖y a - y₀‖ (L / (1 - hmax * L / 2))
        ((M₃ / 24 + L * M₂ / 8) * hmax ^ 2 / (1 - hmax * L / 2)) (meshNode a h n - a) := by
  have herr := ButcherTableau.norm_sub_oneStepSeq_increment_le implicitMidpoint_sum_abs_A_le hf
    (p := 2) (C := (M₃ / 24 + L * M₂ / 8) / (1 - hmax * L / 2)) (by linarith) y₀ hh hb
    (fun t s ht hs hsh hts ↦ by
      have hsL : s * L ≤ hmax * L := by gcongr
      refine (implicitMidpoint_defect_le hy hf hM₂ hy₂ hM₃ ht hs hts
        (hsL.trans_lt hsmall)).trans ?_
      rw [div_mul_eq_mul_div, mul_comm (_ + _)]
      gcongr
      linarith) hn
  convert herr using 2
  · simp only [Fin.sum_univ_one, implicitMidpoint_b, Matrix.cons_val_fin_one, abs_one, mul_one]
    ring
  · ring

end TauCeti
