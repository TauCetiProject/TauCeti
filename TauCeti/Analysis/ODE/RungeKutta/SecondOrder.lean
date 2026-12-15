/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.Lipschitz
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv

/-!
# The explicit midpoint and explicit trapezoidal methods

The two classical explicit Runge–Kutta methods of order two with two stages are the
**explicit midpoint method** (modified Euler method), with tableau `A = (0, 0; 1/2, 0)`,
`b = (0, 1)`, `c = (0, 1/2)` and increment `f (t + h/2) (y + (h/2) • f t y)`, and the
**explicit trapezoidal method** (improved Euler method, often called Heun's method), with tableau
`TauCeti.ButcherTableau.heun` and increment `(1/2) • (f t y + f (t + h) (y + h • f t y))`.

This file bounds their defects along a solution `y` of `y' = f(t, y)` on `[a, b]` with explicit
constants. Write `y' r = f r (y r)`, and suppose that `f` is `L`-Lipschitz in the state, that `y'`
is `M₂`-Lipschitz on `[a, b]` and that `y'` has a derivative `y₂` within `[a, b]` which is
`M₃`-Lipschitz. The defect of Heun's method is the trapezoidal rule residual, at most
`M₃ h³ / 12`, plus `(h/2)` times the difference of the field at the exact value `y (t + h)` and at
the Euler predictor `y t + h • y' t`, which is at most `L M₂ h² / 2` by the first-order Taylor
residual. The defect of the explicit midpoint method is the midpoint rule residual, at most
`M₃ h³ / 24`, plus `h` times the difference of the field at `y (t + h/2)` and at the Euler
predictor `y t + (h/2) • y' t`, which is at most `L M₂ h² / 8`. Both methods have the Lipschitz
constant `L (1 + h L / 2)`, so the convergence theorem for explicit Runge–Kutta methods turns the
defect bounds into global error bounds of order `hmax²`.

## Main declarations

* `TauCeti.ButcherTableau.explicitMidpoint`: the explicit midpoint tableau.

## Main results

* `TauCeti.ButcherTableau.explicitMidpoint_increment`: the increment of the explicit midpoint
  method is `f (t + h/2) (y + (h/2) • f t y)`.
* `TauCeti.ButcherTableau.explicitLipschitzConst_explicitMidpoint`: the explicit midpoint method
  has Lipschitz constant `L (1 + h L / 2)`.
* `TauCeti.ButcherTableau.heun_defect_le` and
  `TauCeti.ButcherTableau.explicitMidpoint_defect_le`: the defects are at most
  `(M₃ / 12 + L M₂ / 4) h³` and `(M₃ / 24 + L M₂ / 8) h³`.
* `TauCeti.ButcherTableau.heun_error_le` and `TauCeti.ButcherTableau.explicitMidpoint_error_le`:
  on a mesh with steps in `[0, hmax]`, the global errors are at most
  `gronwallBound ‖y a - y₀‖ (L (1 + hmax L / 2)) (C hmax²) (t_n - a)`, with `C` the respective
  defect constant.
* `TauCeti.ButcherTableau.lipschitzWith_oneStepSeq_heun`: on a mesh with steps in `[0, hmax]`,
  Heun's method is `exp (L (1 + hmax L / 2) (t_N - t₀))`-Lipschitz in the initial value.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 2.4, methods a) and b), for the two methods and the leading terms of their
  truncation errors.
-/

public section

open Set Finset
open scoped NNReal

namespace TauCeti

namespace ButcherTableau

/-- The **explicit midpoint** tableau (modified Euler method), `A = (0, 0; 1/2, 0)`,
`b = (0, 1)`, `c = (0, 1/2)`. -/
noncomputable def explicitMidpoint : ButcherTableau 2 :=
  { A := !![0, 0; 1 / 2, 0], b := ![0, 1], c := ![0, 1 / 2] }

/-- The stage matrix of the `explicitMidpoint` tableau. -/
@[simp]
theorem explicitMidpoint_A : explicitMidpoint.A = !![0, 0; 1 / 2, 0] := (rfl)

/-- The weights of the `explicitMidpoint` tableau. -/
@[simp]
theorem explicitMidpoint_b : explicitMidpoint.b = ![0, 1] := (rfl)

/-- The stage nodes of the `explicitMidpoint` tableau. -/
@[simp]
theorem explicitMidpoint_c : explicitMidpoint.c = ![0, 1 / 2] := (rfl)

/-- The `explicitMidpoint` tableau is explicit. -/
theorem explicitMidpoint_isExplicit : explicitMidpoint.IsExplicit :=
  isExplicit_iff.mpr (by simp [Fin.forall_fin_two])

section Algebra

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The `explicitMidpoint` stages evaluate the field at the start of the step and at the Euler
predictor for the midpoint. -/
@[simp]
theorem explicitMidpoint_stages (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    explicitMidpoint.stages f t u h = ![f t u, f (t + h / 2) (u + (h / 2) • f t u)] := by
  have hk : explicitMidpoint.IsStage f t u h ![f t u, f (t + h / 2) (u + (h / 2) • f t u)] := by
    rw [isStage_iff]
    intro i
    fin_cases i
    · simp
    · simp [Fin.sum_univ_two, smul_smul, div_eq_inv_mul, mul_comm]
  exact (existsUnique_isStage_of_isExplicit explicitMidpoint_isExplicit f t u h).unique
    explicitMidpoint_isExplicit.isStage_stages hk

/-- The `explicitMidpoint` increment evaluates the field at the midpoint of the step, at the
Euler predictor `u + (h/2) • f t u`. -/
@[simp]
theorem explicitMidpoint_increment (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    explicitMidpoint.increment f t u h = f (t + h / 2) (u + (h / 2) • f t u) := by
  simp [increment_def, Fin.sum_univ_two]

end Algebra

/-- The explicit midpoint method has Lipschitz constant `L (1 + h L / 2)`, the same as Heun's
method (`TauCeti.ButcherTableau.explicitLipschitzConst_heun`). -/
theorem explicitLipschitzConst_explicitMidpoint (L h : ℝ) :
    explicitMidpoint.explicitLipschitzConst L h = L * (1 + h * L / 2) := by
  rw [explicitLipschitzConst_eq_of_two_stages]
  congr 1
  norm_num
  ring

/-! ### Defect bounds -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {y y₂ : ℝ → E} {a b r t h : ℝ} {L M₂ M₃ : ℝ≥0}

/-- If `y'` is `M₂`-Lipschitz on `[a, b]`, and the field at time `r` is `L`-Lipschitz, then for
`t`, `r` in `[a, b]`, in either order, the field at `y r` and at the Euler predictor
`y t + (r - t) • y' t` differ by at most `L M₂ (r - t)² / 2`. -/
private theorem norm_sub_apply_add_smul_le (hy : IsIntegralCurveOn y f (Icc a b))
    (hL : LipschitzWith L (f r)) (hM₂ : LipschitzOnWith M₂ (fun r ↦ f r (y r)) (Icc a b))
    (ht : t ∈ Icc a b) (hr : r ∈ Icc a b) :
    ‖f r (y r) - f r (y t + (r - t) • f t (y t))‖ ≤ L * (M₂ * (r - t) ^ 2 / 2) := by
  refine (hL.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  rw [← sub_sub]
  exact norm_sub_sub_smul_le_of_lipschitzOnWith (fun r hr ↦ hy r hr) hM₂ ht hr

/-- **The defect of Heun's method.** Let `y` solve `y' = f(t, y)` on `[a, b]`, let `f` be
`L`-Lipschitz in the state at the times of `[a, b]`, let `y'` be `M₂`-Lipschitz on `[a, b]`, and
let `y'` have a derivative `y₂` within `[a, b]` which is `M₃`-Lipschitz there. Then for
`a ≤ t`, `0 ≤ h` and `t + h ≤ b`, the defect of the explicit trapezoidal method is at most
`(M₃ / 12 + L M₂ / 4) h³`. -/
theorem heun_defect_le (hy : IsIntegralCurveOn y f (Icc a b))
    (hf : ∀ r ∈ Icc a b, LipschitzWith L (f r))
    (hM₂ : LipschitzOnWith M₂ (fun r ↦ f r (y r)) (Icc a b))
    (hy₂ : ∀ r ∈ Icc a b, HasDerivWithinAt (fun r ↦ f r (y r)) (y₂ r) (Icc a b) r)
    (hM₃ : LipschitzOnWith M₃ y₂ (Icc a b)) (ht : a ≤ t) (hh : 0 ≤ h) (hth : t + h ≤ b) :
    ‖oneStepDefect (heun.increment f) y t h‖ ≤ (M₃ / 12 + L * M₂ / 4) * h ^ 3 := by
  have ht' : t ∈ Icc a b := ⟨ht, by linarith⟩
  have hth' : t + h ∈ Icc a b := ⟨by linarith, hth⟩
  have hR := norm_sub_sub_smul_add_le_of_lipschitzOnWith (fun r hr ↦ hy r hr) hy₂ hM₃ ht hh hth
  have hP := norm_sub_apply_add_smul_le hy (hf _ hth') hM₂ ht' hth'
  rw [add_sub_cancel_left] at hP
  -- The defect is the trapezoidal rule residual plus `h / 2` times the difference of the field at
  -- the exact value and at the Euler predictor.
  have heq : oneStepDefect (heun.increment f) y t h =
      (y (t + h) - y t - (h / 2) • (f t (y t) + f (t + h) (y (t + h)))) +
        (h / 2) • (f (t + h) (y (t + h)) - f (t + h) (y t + h • f t (y t))) := by
    rw [oneStepDefect_def, heun_increment]
    module
  rw [heq]
  calc _ ≤ M₃ * h ^ 3 / 12 + h / 2 * (L * (M₂ * h ^ 2 / 2)) := by
        refine (norm_add_le _ _).trans (add_le_add hR ?_)
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        gcongr
    _ = (M₃ / 12 + L * M₂ / 4) * h ^ 3 := by ring

/-- **The defect of the explicit midpoint method.** Under the hypotheses of
`TauCeti.ButcherTableau.heun_defect_le`, the defect of the explicit midpoint method is at most
`(M₃ / 24 + L M₂ / 8) h³`. -/
theorem explicitMidpoint_defect_le (hy : IsIntegralCurveOn y f (Icc a b))
    (hf : ∀ r ∈ Icc a b, LipschitzWith L (f r))
    (hM₂ : LipschitzOnWith M₂ (fun r ↦ f r (y r)) (Icc a b))
    (hy₂ : ∀ r ∈ Icc a b, HasDerivWithinAt (fun r ↦ f r (y r)) (y₂ r) (Icc a b) r)
    (hM₃ : LipschitzOnWith M₃ y₂ (Icc a b)) (ht : a ≤ t) (hh : 0 ≤ h) (hth : t + h ≤ b) :
    ‖oneStepDefect (explicitMidpoint.increment f) y t h‖ ≤ (M₃ / 24 + L * M₂ / 8) * h ^ 3 := by
  have ht' : t ∈ Icc a b := ⟨ht, by linarith⟩
  have hc : t + h / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hR := norm_sub_sub_smul_apply_add_half_le_of_lipschitzOnWith (fun r hr ↦ hy r hr) hy₂ hM₃
    ht hh hth
  have hP := norm_sub_apply_add_smul_le hy (hf _ hc) hM₂ ht' hc
  rw [add_sub_cancel_left] at hP
  -- The defect is the midpoint rule residual plus `h` times the difference of the field at the
  -- exact midpoint value and at the Euler predictor for the midpoint.
  have heq : oneStepDefect (explicitMidpoint.increment f) y t h =
      (y (t + h) - y t - h • f (t + h / 2) (y (t + h / 2))) +
        h • (f (t + h / 2) (y (t + h / 2)) - f (t + h / 2) (y t + (h / 2) • f t (y t))) := by
    rw [oneStepDefect_def, explicitMidpoint_increment]
    module
  rw [heq]
  calc _ ≤ M₃ * h ^ 3 / 24 + h * (L * (M₂ * (h / 2) ^ 2 / 2)) := by
        refine (norm_add_le _ _).trans (add_le_add hR ?_)
        rw [norm_smul, Real.norm_of_nonneg hh]
        gcongr
    _ = (M₃ / 24 + L * M₂ / 8) * h ^ 3 := by ring

/-! ### Global error bounds -/

/-- **The global error of Heun's method.** Let `y` solve `y' = f(t, y)` on `[a, b]`, let `f` be
`L`-Lipschitz in the state, let `y'` be `M₂`-Lipschitz on `[a, b]` and let `y'` have an
`M₃`-Lipschitz derivative `y₂` within `[a, b]`. On every mesh from `a` with steps in `[0, hmax]`
and last node `t_N ≤ b`, the numerical solution from `y₀` satisfies, for `n ≤ N`,
`‖y (t_n) - Y n‖ ≤ gronwallBound ‖y a - y₀‖ (L (1 + hmax L / 2))
((M₃ / 12 + L M₂ / 4) hmax²) (t_n - a)`. -/
theorem heun_error_le (hy : IsIntegralCurveOn y f (Icc a b)) (hf : ∀ r, LipschitzWith L (f r))
    (hM₂ : LipschitzOnWith M₂ (fun r ↦ f r (y r)) (Icc a b))
    (hy₂ : ∀ r ∈ Icc a b, HasDerivWithinAt (fun r ↦ f r (y r)) (y₂ r) (Icc a b) r)
    (hM₃ : LipschitzOnWith M₃ y₂ (Icc a b)) (y₀ : E) {h : ℕ → ℝ} {hmax : ℝ} {N n : ℕ}
    (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hb : meshNode a h N ≤ b) (hn : n ≤ N) :
    ‖y (meshNode a h n) - oneStepSeq (heun.increment f) a h y₀ n‖ ≤
      gronwallBound ‖y a - y₀‖ (L * (1 + hmax * L / 2)) ((M₃ / 12 + L * M₂ / 4) * hmax ^ 2)
        (meshNode a h n - a) := by
  rw [← explicitLipschitzConst_heun]
  exact norm_sub_oneStepSeq_increment_le_of_isExplicit heun_isExplicit hf (p := 2) y₀ hh hb
    (fun _ _ ht hs _ hts ↦ heun_defect_le hy (fun r _ ↦ hf r) hM₂ hy₂ hM₃ ht hs hts) hn

/-- **The global error of the explicit midpoint method.** Under the hypotheses of
`TauCeti.ButcherTableau.heun_error_le`, the numerical solution of the explicit midpoint method
satisfies `‖y (t_n) - Y n‖ ≤ gronwallBound ‖y a - y₀‖ (L (1 + hmax L / 2))
((M₃ / 24 + L M₂ / 8) hmax²) (t_n - a)` for `n ≤ N`. -/
theorem explicitMidpoint_error_le (hy : IsIntegralCurveOn y f (Icc a b))
    (hf : ∀ r, LipschitzWith L (f r)) (hM₂ : LipschitzOnWith M₂ (fun r ↦ f r (y r)) (Icc a b))
    (hy₂ : ∀ r ∈ Icc a b, HasDerivWithinAt (fun r ↦ f r (y r)) (y₂ r) (Icc a b) r)
    (hM₃ : LipschitzOnWith M₃ y₂ (Icc a b)) (y₀ : E) {h : ℕ → ℝ} {hmax : ℝ} {N n : ℕ}
    (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax) (hb : meshNode a h N ≤ b) (hn : n ≤ N) :
    ‖y (meshNode a h n) - oneStepSeq (explicitMidpoint.increment f) a h y₀ n‖ ≤
      gronwallBound ‖y a - y₀‖ (L * (1 + hmax * L / 2)) ((M₃ / 24 + L * M₂ / 8) * hmax ^ 2)
        (meshNode a h n - a) := by
  rw [← explicitLipschitzConst_explicitMidpoint]
  exact norm_sub_oneStepSeq_increment_le_of_isExplicit explicitMidpoint_isExplicit hf (p := 2) y₀
    hh hb (fun _ _ ht hs _ hts ↦ explicitMidpoint_defect_le hy (fun r _ ↦ hf r) hM₂ hy₂ hM₃ ht hs
      hts) hn

/-! ### Dependence on the initial value -/

/-- **Lipschitz dependence of Heun's method on the initial value.** If `f` is `L`-Lipschitz in the
state and the steps lie in `[0, hmax]`, then the value of Heun's method after `N` steps is
`exp (L (1 + hmax L / 2) (t_N - t₀))`-Lipschitz in the initial value. -/
theorem lipschitzWith_oneStepSeq_heun (hf : ∀ t, LipschitzWith L (f t)) {t₀ hmax : ℝ}
    {h : ℕ → ℝ} {N : ℕ} (hh : ∀ n < N, 0 ≤ h n ∧ h n ≤ hmax) :
    LipschitzWith (Real.exp ((L * (1 + hmax * L / 2)).toNNReal * (meshNode t₀ h N - t₀))).toNNReal
      fun y₀ ↦ oneStepSeq (heun.increment f) t₀ h y₀ N := by
  refine LipschitzWith.of_dist_le' fun y₀ y₀' ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine norm_oneStepSeq_sub_oneStepSeq_le (fun n hn ↦ (hh n hn).1) (fun n hn ↦ ?_) y₀ y₀' le_rfl
  refine (lipschitzWith_increment_of_isExplicit heun_isExplicit hf _ _).weaken
    (Real.toNNReal_le_toNNReal ?_)
  rw [abs_of_nonneg (hh n hn).1, ← explicitLipschitzConst_heun]
  exact monotoneOn_explicitLipschitzConst heun L.coe_nonneg (mem_Ici.2 (hh n hn).1)
    (mem_Ici.2 ((hh n hn).1.trans (hh n hn).2)) (hh n hn).2

end ButcherTableau

end TauCeti
