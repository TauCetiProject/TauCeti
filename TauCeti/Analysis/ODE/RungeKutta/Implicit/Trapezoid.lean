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
import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv

/-!
# The trapezoidal rule

The trapezoidal rule is the two-stage Runge–Kutta method with tableau `A = (0, 0; 1/2, 1/2)`,
`b = (1/2, 1/2)`, `c = (0, 1)`. Its first stage is `f t y`, and its increment `Φ` solves
`Φ = (1/2) • (f t y + f (t + h) (y + h • Φ))`, so its step `z = y + h • Φ` solves
`z = y + (h/2) • (f t y + f (t + h) z)`.

The absolute row sums of its matrix are `0` and `1`, so the general solvability theorem
`TauCeti.ButcherTableau.existsUnique_isStage` gives a unique stage vector only for `|h| L < 1`
when `f` is `L`-Lipschitz in the state. Since the first stage is explicit, the second one is the
fixed point of a map of the state space with Lipschitz constant `|h| L / 2`, so on a complete
space the stage vector is unique for `|h| L < 2`, and the increment is then Lipschitz in the
state with constant `L / (1 - |h| L / 2)`.

The defect `e` of the method along a solution `y` of `y' = f (t, y)` on `[a, b]` is the
trapezoidal rule residual, at most `M₃ h³ / 12` when the derivative `y₂` of `y' r = f r (y r)` is
`M₃`-Lipschitz, plus `(h/2)` times the difference of the field at `y (t + h)` and at the numerical
value `y (t + h) - e`. Solving for `‖e‖` gives the bound `M₃ h³ / (12 (1 - h L / 2))` for
`h L < 2`, and the convergence theorem turns it into a global error bound of order `hmax²`.

## Main declarations

* `TauCeti.trapezoid`: the tableau of the trapezoidal rule.

## Main results

* `TauCeti.trapezoid_increment_eq` and `TauCeti.trapezoid_step_eq`: the equations solved by the
  increment and by the step of the method.
* `TauCeti.trapezoid_existsUnique_isStage`: for `|h| L < 2` the stage equations have exactly one
  solution.
* `TauCeti.trapezoid_norm_increment_sub_le`: for `|h| L < 2` the increment is Lipschitz in the
  state with constant `L / (1 - |h| L / 2)`.
* `TauCeti.trapezoid_defect_le`: the defect is at most `M₃ h³ / (12 (1 - h L / 2))`.
* `TauCeti.trapezoid_error_le`: on a mesh with steps in `[0, hmax]`, `hmax L < 2`, the global
  error is at most
  `gronwallBound ‖y a - y₀‖ (L / (1 - hmax L / 2)) (M₃ hmax² / (12 (1 - hmax L / 2))) (t_n - a)`.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 2.1 for the trapezoidal rule, the `θ`-method (16) with `θ = 1/2`, and
  Section 2.2, (21), for its global error.
* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Section II.7, for the trapezoidal rule as a Runge–Kutta
  method.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

/-- The tableau of the **trapezoidal rule**, `A = (0, 0; 1/2, 1/2)`, `b = (1/2, 1/2)`,
`c = (0, 1)`. -/
noncomputable def trapezoid : ButcherTableau 2 := ⟨!![0, 0; 1 / 2, 1 / 2], ![1 / 2, 1 / 2], ![0, 1]⟩

/-- The stage matrix of the trapezoidal tableau. -/
@[simp]
theorem trapezoid_A : trapezoid.A = !![0, 0; 1 / 2, 1 / 2] := (rfl)

/-- The weights of the trapezoidal tableau. -/
@[simp]
theorem trapezoid_b : trapezoid.b = ![1 / 2, 1 / 2] := (rfl)

/-- The nodes of the trapezoidal tableau. -/
@[simp]
theorem trapezoid_c : trapezoid.c = ![0, 1] := (rfl)

section Tableau

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : ℝ → E → E} {t h : ℝ} {u : E}

/-- The stage equations of the trapezoidal tableau: the first stage is `f t u` and the second
solves `k 1 = f (t + h) (u + (h/2) • (k 0 + k 1))`. -/
theorem trapezoid_isStage_iff {k : Fin 2 → E} :
    trapezoid.IsStage f t u h k ↔ k 0 = f t u ∧ k 1 = f (t + h) (u + (h / 2) • (k 0 + k 1)) := by
  simp [ButcherTableau.isStage_iff, Fin.forall_fin_two, Fin.sum_univ_two, smul_smul,
    div_eq_mul_inv]

/-- If the stage equations of the trapezoidal tableau have exactly one solution, the increment
`Φ` solves `Φ = (1/2) • (f t u + f (t + h) (u + h • Φ))`. -/
theorem trapezoid_increment_eq (hk : ∃! k, trapezoid.IsStage f t u h k) :
    trapezoid.increment f t u h =
      (1 / 2 : ℝ) • (f t u + f (t + h) (u + h • trapezoid.increment f t u h)) := by
  obtain ⟨h₀, h₁⟩ := trapezoid_isStage_iff.mp (ButcherTableau.isStage_stages hk)
  have hinc : trapezoid.increment f t u h =
      (1 / 2 : ℝ) • (trapezoid.stages f t u h 0 + trapezoid.stages f t u h 1) := by
    simp [ButcherTableau.increment_def, Fin.sum_univ_two, smul_add]
  have hsmul : h • trapezoid.increment f t u h =
      (h / 2) • (trapezoid.stages f t u h 0 + trapezoid.stages f t u h 1) := by
    rw [hinc]
    module
  rw [hsmul, ← h₁, ← h₀, ← hinc]

/-- If the stage equations of the trapezoidal tableau have exactly one solution, the step
`z = u + h • Φ` solves the trapezoidal equation `z = u + (h/2) • (f t u + f (t + h) z)`. -/
theorem trapezoid_step_eq (hk : ∃! k, trapezoid.IsStage f t u h k) :
    u + h • trapezoid.increment f t u h =
      u + (h / 2) • (f t u + f (t + h) (u + h • trapezoid.increment f t u h)) := by
  conv_lhs => rw [trapezoid_increment_eq hk]
  module

end Tableau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {L : ℝ≥0}

/-- **Unique solvability of the trapezoidal stage equations.** On a complete space, if `f` is
`L`-Lipschitz in the state and `|h| L < 2`, the stage equations of the trapezoidal tableau have
exactly one solution: the second stage is the fixed point of the contraction
`v ↦ f (t + h) (u + (h/2) • (f t u + v))`, with constant `|h| L / 2`. -/
theorem trapezoid_existsUnique_isStage [CompleteSpace E] (hf : ∀ r, LipschitzWith L (f r))
    {h : ℝ} (hhL : |h| * L < 2) (t : ℝ) (u : E) : ∃! k, trapezoid.IsStage f t u h k := by
  set g : E → E := fun v ↦ f (t + h) (u + (h / 2) • (f t u + v))
  have hg : ContractingWith (|h| * L / 2).toNNReal g := by
    refine ⟨Real.toNNReal_lt_one.2 (by linarith), LipschitzWith.of_dist_le_mul fun v v' ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
    calc ‖g v - g v'‖ ≤ L * ‖(u + (h / 2) • (f t u + v)) - (u + (h / 2) • (f t u + v'))‖ :=
          (hf (t + h)).norm_sub_le _ _
      _ = |h| * L / 2 * ‖v - v'‖ := by
        rw [show (u + (h / 2) • (f t u + v)) - (u + (h / 2) • (f t u + v')) =
          (h / 2) • (v - v') by module, norm_smul, Real.norm_eq_abs, abs_div, abs_two]
        ring
  refine ⟨![f t u, ContractingWith.fixedPoint g hg], trapezoid_isStage_iff.mpr
    ⟨Matrix.cons_val_zero _ _, ?_⟩, fun k hk ↦ ?_⟩
  · rw [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_zero]
    exact (hg.fixedPoint_isFixedPt (f := g)).symm
  obtain ⟨h₀, h₁⟩ := trapezoid_isStage_iff.mp hk
  have hfix : Function.IsFixedPt g (k 1) := by
    simp only [Function.IsFixedPt, g, ← h₀]
    exact h₁.symm
  refine funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [Matrix.cons_val_zero, h₀]
  · rw [Matrix.cons_val_one, Matrix.cons_val_zero, hg.fixedPoint_unique hfix]

/-- **The Lipschitz constant of the trapezoidal rule.** On a complete space, if `f` is
`L`-Lipschitz in the state and `|h| L < 2`, the increment of the trapezoidal rule satisfies
`‖Φ t u h - Φ t u' h‖ ≤ L / (1 - |h| L / 2) ‖u - u'‖`. -/
theorem trapezoid_norm_increment_sub_le [CompleteSpace E] (hf : ∀ r, LipschitzWith L (f r))
    {h : ℝ} (hhL : |h| * L < 2) (t : ℝ) (u u' : E) :
    ‖trapezoid.increment f t u h - trapezoid.increment f t u' h‖ ≤
      L / (1 - |h| * L / 2) * ‖u - u'‖ := by
  have hΦ := trapezoid_increment_eq (trapezoid_existsUnique_isStage hf hhL t u)
  have hΦ' := trapezoid_increment_eq (trapezoid_existsUnique_isStage hf hhL t u')
  set Φ := trapezoid.increment f t u h
  set Φ' := trapezoid.increment f t u' h
  have h₀ := (hf t).norm_sub_le u u'
  have h₁ := (hf (t + h)).norm_sub_le (u + h • Φ) (u' + h • Φ')
  have hdiff : ‖(u + h • Φ) - (u' + h • Φ')‖ ≤ ‖u - u'‖ + |h| * ‖Φ - Φ'‖ := by
    rw [show (u + h • Φ) - (u' + h • Φ') = (u - u') + h • (Φ - Φ') by module, ← Real.norm_eq_abs,
      ← norm_smul]
    exact norm_add_le _ _
  -- The difference of the increments is half the sum of the two differences of field values.
  have hle : ‖Φ - Φ'‖ ≤ L * ‖u - u'‖ + |h| * L / 2 * ‖Φ - Φ'‖ := by
    calc ‖Φ - Φ'‖ = ‖(1 / 2 : ℝ) • ((f t u - f t u') +
          (f (t + h) (u + h • Φ) - f (t + h) (u' + h • Φ')))‖ := by
          conv_lhs => rw [hΦ, hΦ']
          congr 1
          module
      _ ≤ 1 / 2 * (L * ‖u - u'‖ + L * (‖u - u'‖ + |h| * ‖Φ - Φ'‖)) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        gcongr
        refine (norm_add_le _ _).trans (add_le_add h₀ (h₁.trans ?_))
        gcongr
      _ = L * ‖u - u'‖ + |h| * L / 2 * ‖Φ - Φ'‖ := by ring
  rw [div_mul_eq_mul_div]
  exact le_div_of_le_add_mul (by linarith) hle

/-- **The defect of the trapezoidal rule.** On a complete space, let `y` solve `y' = f (t, y)` on
`[a, b]`, let `f` be `L`-Lipschitz in the state and let `y'` have a derivative `y₂` within
`[a, b]` which is `M₃`-Lipschitz there. For `a ≤ t`, `0 ≤ h`, `t + h ≤ b` and `h L < 2`, the
defect of the trapezoidal rule is at most `M₃ h³ / (12 (1 - h L / 2))`. -/
theorem trapezoid_defect_le [CompleteSpace E] {y y₂ : ℝ → E} {a b t h : ℝ} {M₃ : ℝ≥0}
    (hy : IsIntegralCurveOn y f (Icc a b)) (hf : ∀ r, LipschitzWith L (f r))
    (hy₂ : ∀ r ∈ Icc a b, HasDerivWithinAt (fun r ↦ f r (y r)) (y₂ r) (Icc a b) r)
    (hM₃ : LipschitzOnWith M₃ y₂ (Icc a b)) (ht : a ≤ t) (hh : 0 ≤ h) (hth : t + h ≤ b)
    (hL : h * L < 2) :
    ‖oneStepDefect (trapezoid.increment f) y t h‖ ≤ M₃ * h ^ 3 / (12 * (1 - h * L / 2)) := by
  have hinc := trapezoid_increment_eq
    (trapezoid_existsUnique_isStage hf (by rwa [abs_of_nonneg hh]) t (y t))
  have hR := norm_sub_sub_smul_add_le_of_lipschitzOnWith (fun r hr ↦ hy r hr) hy₂ hM₃ ht hh hth
  set D := oneStepDefect (trapezoid.increment f) y t h with hD
  -- The numerical value `y t + h • Φ` is `y (t + h) - D`, so the defect is the trapezoidal rule
  -- residual plus `h / 2` times the difference of the field at `y (t + h)` and at
  -- `y (t + h) - D`.
  have hnum : y (t + h) - D = y t + h • trapezoid.increment f t (y t) h := by
    rw [hD, oneStepDefect_def]
    abel
  have heq : D = (y (t + h) - y t - (h / 2) • (f t (y t) + f (t + h) (y (t + h)))) +
      (h / 2) • (f (t + h) (y (t + h)) - f (t + h) (y (t + h) - D)) := by
    rw [hnum]
    conv_lhs => rw [hD, oneStepDefect_def, hinc]
    module
  have hlip : ‖f (t + h) (y (t + h)) - f (t + h) (y (t + h) - D)‖ ≤ L * ‖D‖ := by
    simpa using (hf (t + h)).norm_sub_le (y (t + h)) (y (t + h) - D)
  have hle : ‖D‖ ≤ M₃ * h ^ 3 / 12 + h / 2 * (L * ‖D‖) := by
    calc ‖D‖ = ‖(y (t + h) - y t - (h / 2) • (f t (y t) + f (t + h) (y (t + h)))) +
          (h / 2) • (f (t + h) (y (t + h)) - f (t + h) (y (t + h) - D))‖ := congrArg _ heq
      _ ≤ M₃ * h ^ 3 / 12 + h / 2 * (L * ‖D‖) := by
        refine (norm_add_le _ _).trans (add_le_add hR ?_)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        gcongr
  refine (le_div_of_le_add_mul (R := (M₃ : ℝ) * h ^ 3 / 12) (c := h * L / 2) (by linarith)
    (hle.trans_eq (by ring))).trans_eq ?_
  rw [div_div]

/-- **The global error of the trapezoidal rule.** On a complete space, let `y` solve
`y' = f (t, y)` on `[a, b]`, let `f` be `L`-Lipschitz in the state and let `y'` have an
`M₃`-Lipschitz derivative `y₂` within `[a, b]`. On every mesh from `a` with steps in `[0, hmax]`,
`hmax L < 2`, and last node `t_N ≤ b`, the numerical solution from `y₀` satisfies, for `n ≤ N`,
`‖y (t_n) - Y n‖ ≤ gronwallBound ‖y a - y₀‖ (L / (1 - hmax L / 2))
(M₃ hmax² / (12 (1 - hmax L / 2))) (t_n - a)`. -/
theorem trapezoid_error_le [CompleteSpace E] {y y₂ : ℝ → E} {a b : ℝ} {M₃ : ℝ≥0}
    (hy : IsIntegralCurveOn y f (Icc a b)) (hf : ∀ r, LipschitzWith L (f r))
    (hy₂ : ∀ r ∈ Icc a b, HasDerivWithinAt (fun r ↦ f r (y r)) (y₂ r) (Icc a b) r)
    (hM₃ : LipschitzOnWith M₃ y₂ (Icc a b)) (y₀ : E) {h : ℕ → ℝ} {hmax : ℝ} {N n : ℕ}
    (hsmall : hmax * L < 2) (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hb : meshNode a h N ≤ b)
    (hn : n ≤ N) :
    ‖y (meshNode a h n) - oneStepSeq (trapezoid.increment f) a h y₀ n‖ ≤
      gronwallBound ‖y a - y₀‖ (L / (1 - hmax * L / 2))
        (M₃ * hmax ^ 2 / (12 * (1 - hmax * L / 2))) (meshNode a h n - a) := by
  have hK : 0 ≤ L / (1 - hmax * L / 2) := div_nonneg L.coe_nonneg (by linarith)
  -- Every step `s ∈ [0, hmax]` has `|s| L < 2`, and the Lipschitz constant grows with `|s|`.
  have hlip (k : ℕ) (hk : k < N) : LipschitzWith (L / (1 - hmax * L / 2)).toNNReal
      fun u ↦ trapezoid.increment f (meshNode a h k) u (h k) := by
    have habs : |h k| ≤ hmax := (abs_of_nonneg (hh k hk).1).trans_le (hh k hk).2
    have hkL : |h k| * L ≤ hmax * L := by gcongr
    refine LipschitzWith.of_dist_le' fun u u' ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (trapezoid_norm_increment_sub_le hf (hkL.trans_lt hsmall) _ u u').trans ?_
    gcongr
    linarith
  have herr := norm_sub_oneStepSeq_le (p := 2) (C := M₃ / (12 * (1 - hmax * L / 2))) y₀ hh hb hlip
    (fun t s ht hs hsh hts ↦ by
      have hsL : s * L ≤ hmax * L := by gcongr
      refine (trapezoid_defect_le hy hf hy₂ hM₃ ht hs hts (hsL.trans_lt hsmall)).trans ?_
      rw [div_mul_eq_mul_div, mul_comm (M₃ : ℝ)]
      gcongr
      linarith) hn
  rw [Real.coe_toNNReal _ hK] at herr
  convert herr using 2
  ring

end TauCeti
