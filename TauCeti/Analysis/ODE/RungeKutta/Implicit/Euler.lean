/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.Analysis.ODE.OneStep.Basic
public import TauCeti.Analysis.ODE.RungeKutta.Solvability
import TauCeti.Analysis.Calculus.Taylor.LipschitzDeriv
import TauCeti.Analysis.ODE.Gronwall.Discrete
import Mathlib.Tactic.Module

/-!
# The implicit Euler method

The implicit Euler method for `y' = f (t, y)` advances from `Y n` at the node `t_n` to the
solution `Y (n + 1)` of `Y (n + 1) = Y n + h n • f (t_(n+1)) (Y (n + 1))`. This file first bounds
its global error on a real inner product space when the field `f` satisfies a *one-sided Lipschitz
condition* `⟪f r u - f r v, u - v⟫ ≤ μ ‖u - v‖²`. The bound involves `μ`, which may be negative,
and the Lipschitz constant of the exact velocity, but no Lipschitz constant of `f` in the state.
For stiff problems every such Lipschitz constant is huge, while `μ` stays moderate, so this is the
error bound that applies to them (B-convergence). The iterates `Y n` are a hypothesis: neither
their existence nor their uniqueness is asserted.

* `TauCeti.one_sub_mul_mul_norm_sub_le_of_eq_add_smul`: two solutions `u'`, `v'` of
  implicit Euler equations `u' = u + h • g u'`, `v' = v + h • g v'` with `h ≥ 0` and a one-sided
  Lipschitz `g` satisfy `(1 - h μ) ‖u' - v'‖ ≤ ‖u - v‖`. For a dissipative `g` (`μ = 0`) the
  implicit Euler step is nonexpansive.
* `TauCeti.implicitEuler_error_succ_le`: one step of the error recursion. The exact solution
  satisfies the implicit Euler equation up to a defect of norm at most `M h² / 2` when its
  velocity is `M`-Lipschitz, so `(1 - h μ) ‖y (t + h) - Y'‖ ≤ ‖y t - Y‖ + M h² / 2`.
* `TauCeti.implicitEuler_error_le_of_oneSidedLipschitz`: the global error bound
  `‖y (t_n) - Y n‖ ≤ (∏ k < n, (1 - h k μ)⁻¹) ‖y a - Y 0‖ +
    ∑ k < n, (M h_k² / 2) ∏ k ≤ j < n, (1 - h j μ)⁻¹`
  for steps with `0 ≤ h k` and `h k μ < 1`.
* `TauCeti.implicitEuler_error_le_of_dissipative`: for a dissipative field (which covers every
  one-sided Lipschitz constant `μ ≤ 0`) and steps at most `hmax`, the error is at most
  `‖y a - Y 0‖ + M hmax (t_n - a) / 2`.

As a Runge–Kutta method, the implicit Euler method has the one-stage tableau
`TauCeti.implicitEuler`, `A = (1)`, `b = (1)`, `c = (1)`. Its increment `Φ` solves
`Φ = f (t + h) (y + h • Φ)`, so its step `z = y + h • Φ` solves `z = y + h • f (t + h) z`. On a
complete space, for a field that is `L`-Lipschitz in the state, the stage equation has exactly
one solution when `|h| L < 1`, by `TauCeti.ButcherTableau.existsUnique_isStage`. The defect `e`
along a solution `y` is then the backward Taylor residual of `y` at `t + h` plus `h` times the
difference of the field at `y (t + h)` and at `y (t + h) - e`, which gives the nonstiff bounds:

* `TauCeti.implicitEuler_increment_eq` and `TauCeti.implicitEuler_step_eq`: the equations solved
  by the increment and by the step of the method.
* `TauCeti.implicitEuler_defect_le`: for `0 ≤ h` and `h L < 1`, the defect is at most
  `M h² / (2 (1 - h L))` when the velocity of the solution is `M`-Lipschitz.
* `TauCeti.implicitEuler_error_le`: on a mesh with steps in `[0, hmax]`, `hmax L < 1`, the global
  error is at most
  `gronwallBound ‖y a - y₀‖ (L / (1 - hmax L)) (M hmax / (2 (1 - hmax L))) (t_n - a)`.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, University of
  Oxford, 2022, Section 5, Definitions 15 and 16 (dissipative and one-sided Lipschitz fields).
* E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer, 1996, Section IV.15 (B-convergence).
* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer, 1993, Section II.7, for the implicit Euler method as a Runge–Kutta
  method.
-/

public section

open Finset Set
open scoped InnerProductSpace NNReal

namespace TauCeti

section Step

variable {F : Type*} [SeminormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **Stability of one implicit Euler step.** If `u' = u + h • g u'` and `v' = v + h • g v'` with
`h ≥ 0`, and `g` satisfies the one-sided Lipschitz bound `⟪g u' - g v', u' - v'⟫ ≤ μ ‖u' - v'‖²`
at the pair `(u', v')`, then `(1 - h μ) ‖u' - v'‖ ≤ ‖u - v‖`. No sign of `μ` or of `1 - h μ` is
assumed. -/
theorem one_sub_mul_mul_norm_sub_le_of_eq_add_smul {g : F → F} {h μ : ℝ} {u v u' v' : F}
    (hh : 0 ≤ h) (hg : ⟪g u' - g v', u' - v'⟫_ℝ ≤ μ * ‖u' - v'‖ ^ 2)
    (hu : u' = u + h • g u') (hv : v' = v + h • g v') :
    (1 - h * μ) * ‖u' - v'‖ ≤ ‖u - v‖ := by
  have hw : u' - v' = (u - v) + h • (g u' - g v') := by
    calc u' - v' = (u + h • g u') - (v + h • g v') := by rw [← hu, ← hv]
      _ = (u - v) + h • (g u' - g v') := by rw [smul_sub]; abel
  -- Pair the equation for `u' - v'` with `u' - v'` itself.
  have key : ‖u' - v'‖ ^ 2 ≤ ‖u - v‖ * ‖u' - v'‖ + h * (μ * ‖u' - v'‖ ^ 2) := by
    calc ‖u' - v'‖ ^ 2 = ⟪u' - v', u' - v'⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪u - v, u' - v'⟫_ℝ + h * ⟪g u' - g v', u' - v'⟫_ℝ := by
        nth_rewrite 1 [hw]
        rw [inner_add_left, real_inner_smul_left]
      _ ≤ ‖u - v‖ * ‖u' - v'‖ + h * (μ * ‖u' - v'‖ ^ 2) :=
        add_le_add (real_inner_le_norm _ _) (mul_le_mul_of_nonneg_left hg hh)
  rcases (norm_nonneg (u' - v')).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ hpos
    nlinarith

end Step

/-- The backward Taylor residual of a solution: if `y` solves `y' = f (t, y)` on `[a, b]` with
`M`-Lipschitz velocity and `t`, `t + h` lie in `[a, b]`, the implicit Euler equation holds along
`y` up to `‖y (t + h) - y t - h • f (t + h) (y (t + h))‖ ≤ M / 2 * h ^ 2`. -/
private theorem norm_sub_sub_smul_apply_add_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → E} {y : ℝ → E} {a b t h : ℝ} {M : ℝ≥0}
    (hy : IsIntegralCurveOn y f (Icc a b)) (hM : LipschitzOnWith M (fun r ↦ f r (y r)) (Icc a b))
    (ht : t ∈ Icc a b) (hth : t + h ∈ Icc a b) :
    ‖y (t + h) - y t - h • f (t + h) (y (t + h))‖ ≤ M / 2 * h ^ 2 :=
  calc ‖y (t + h) - y t - h • f (t + h) (y (t + h))‖ =
        ‖y t - y (t + h) - (t - (t + h)) • f (t + h) (y (t + h))‖ := by
        rw [← norm_neg]
        congr 1
        module
    _ ≤ M * (t - (t + h)) ^ 2 / 2 :=
      norm_sub_sub_smul_le_of_lipschitzOnWith (fun r hr ↦ hy r hr) hM hth ht
    _ = M / 2 * h ^ 2 := by ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {f : ℝ → F → F} {y : ℝ → F} {a b μ : ℝ} {M : ℝ≥0}

/-- **One step of the error recursion of the implicit Euler method.** Let `y` solve
`y' = f (t, y)` on `[a, b]` with `M`-Lipschitz velocity `r ↦ f r (y r)`, let `t` and `t + h` lie
in `[a, b]` with `h ≥ 0`, and let `f (t + h)` satisfy the one-sided Lipschitz bound with constant
`μ` at the pair `(y (t + h), Y')`. If `Y' = Y + h • f (t + h) Y'`, then
`(1 - h μ) ‖y (t + h) - Y'‖ ≤ ‖y t - Y‖ + M h² / 2`. -/
theorem implicitEuler_error_succ_le (hy : IsIntegralCurveOn y f (Icc a b))
    (hM : LipschitzOnWith M (fun r ↦ f r (y r)) (Icc a b)) {t h : ℝ} (ht : t ∈ Icc a b)
    (hth : t + h ∈ Icc a b) (hh : 0 ≤ h) {Y Y' : F}
    (hf : ⟪f (t + h) (y (t + h)) - f (t + h) Y', y (t + h) - Y'⟫_ℝ ≤
      μ * ‖y (t + h) - Y'‖ ^ 2)
    (hY : Y' = Y + h • f (t + h) Y') :
    (1 - h * μ) * ‖y (t + h) - Y'‖ ≤ ‖y t - Y‖ + M / 2 * h ^ 2 := by
  -- The exact solution satisfies the implicit Euler equation up to the defect `δ`, the backward
  -- Taylor residual of `y` at `t + h`.
  set δ := y (t + h) - y t - h • f (t + h) (y (t + h)) with hδ_def
  have hδ : ‖δ‖ ≤ M / 2 * h ^ 2 := norm_sub_sub_smul_apply_add_le hy hM ht hth
  have hexact : y (t + h) = (y t + δ) + h • f (t + h) (y (t + h)) := by
    rw [hδ_def]
    abel
  have hstep := one_sub_mul_mul_norm_sub_le_of_eq_add_smul hh hf hexact hY
  have htri : ‖y t + δ - Y‖ ≤ ‖y t - Y‖ + ‖δ‖ := by
    rw [add_sub_right_comm]
    exact norm_add_le _ _
  linarith

/-- **B-convergence of the implicit Euler method.** Let `y` solve `y' = f (t, y)` on `[a, b]`
with `M`-Lipschitz velocity `r ↦ f r (y r)`, and let `f r` satisfy the one-sided Lipschitz
condition `⟪f r u - f r v, u - v⟫ ≤ μ ‖u - v‖²` for `r ∈ [a, b]`. Let the first `N` steps satisfy
`0 ≤ h k` and `h k μ < 1`, with `t_N ≤ b` for the nodes `t_k = meshNode a h k`, and let `Y`
satisfy the implicit Euler equations `Y (k + 1) = Y k + h k • f (t_(k+1)) (Y (k + 1))` for
`k < N`. Then for `n ≤ N`
`‖y (t_n) - Y n‖ ≤ (∏ k < n, (1 - h k μ)⁻¹) ‖y a - Y 0‖ +
  ∑ k < n, (M h_k² / 2) ∏ k ≤ j < n, (1 - h j μ)⁻¹`.
No Lipschitz constant of `f` in the state enters the bound. -/
theorem implicitEuler_error_le_of_oneSidedLipschitz (hy : IsIntegralCurveOn y f (Icc a b))
    (hM : LipschitzOnWith M (fun r ↦ f r (y r)) (Icc a b))
    (hf : ∀ r ∈ Icc a b, ∀ u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ μ * ‖u - v‖ ^ 2)
    {h : ℕ → ℝ} {Y : ℕ → F} {N n : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k * μ < 1)
    (hb : meshNode a h N ≤ b)
    (hY : ∀ k < N, Y (k + 1) = Y k + h k • f (meshNode a h (k + 1)) (Y (k + 1)))
    (hn : n ≤ N) :
    ‖y (meshNode a h n) - Y n‖ ≤
      (∏ k ∈ range n, (1 - h k * μ)⁻¹) * ‖y a - Y 0‖ +
        ∑ k ∈ range n, M / 2 * h k ^ 2 * ∏ j ∈ Ico k n, (1 - h j * μ)⁻¹ := by
  have hh₀ : ∀ k < N, 0 ≤ h k := fun k hk ↦ (hh k hk).1
  -- The error recursion `e (k + 1) ≤ c k * e k + β k` for `k < N`.
  have hstep (k : ℕ) (hk : k < N) :
      ‖y (meshNode a h (k + 1)) - Y (k + 1)‖ ≤
        (1 - h k * μ)⁻¹ * ‖y (meshNode a h k) - Y k‖ + M / 2 * h k ^ 2 * (1 - h k * μ)⁻¹ := by
    have hpos : 0 < 1 - h k * μ := sub_pos.2 (hh k hk).2
    have htk := meshNode_mem_Icc hh₀ hb hk.le
    have htk' := meshNode_mem_Icc hh₀ hb (Nat.succ_le_of_lt hk)
    have hYk := hY k hk
    rw [meshNode_succ] at htk' hYk ⊢
    have herr := implicitEuler_error_succ_le hy hM htk htk' (hh₀ k hk) (hf _ htk' _ _) hYk
    rw [show ∀ x z : ℝ, (1 - h k * μ)⁻¹ * x + z * (1 - h k * μ)⁻¹ = (x + z) / (1 - h k * μ)
      from fun x z ↦ by ring, le_div_iff₀ hpos]
    linarith
  have hgron := discrete_gronwall_prod_of_le (u := fun k ↦ ‖y (meshNode a h k) - Y k‖)
    (c := fun k ↦ (1 - h k * μ)⁻¹) (b := fun k ↦ M / 2 * h k ^ 2 * (1 - h k * μ)⁻¹) hstep
    (fun k hk ↦ inv_nonneg.2 (sub_pos.2 (hh k hk).2).le) hn
  simp only [meshNode_zero] at hgron
  refine hgron.trans_eq ?_
  rw [mul_comm ‖y a - Y 0‖]
  congr 1
  -- Move the step's own factor `(1 - h k μ)⁻¹` into the product.
  refine sum_congr rfl fun k hk ↦ ?_
  rw [prod_eq_prod_Ico_succ_bot (Finset.mem_range.1 hk)]
  ring

/-- **The implicit Euler method on dissipative fields.** Let `y` solve `y' = f (t, y)` on
`[a, b]` with `M`-Lipschitz velocity, and let `f r` be dissipative,
`⟪f r u - f r v, u - v⟫ ≤ 0`, for `r ∈ [a, b]`; this holds for every field with a one-sided
Lipschitz constant `μ ≤ 0`. Let the first `N` steps lie in `[0, hmax]`, with `t_N ≤ b`, and let
`Y` satisfy the implicit Euler equations for `k < N`. Then for `n ≤ N` the error is at most
`‖y a - Y 0‖ + M hmax (t_n - a) / 2`, whatever the stiffness of `f`. -/
theorem implicitEuler_error_le_of_dissipative (hy : IsIntegralCurveOn y f (Icc a b))
    (hM : LipschitzOnWith M (fun r ↦ f r (y r)) (Icc a b))
    (hf : ∀ r ∈ Icc a b, ∀ u v, ⟪f r u - f r v, u - v⟫_ℝ ≤ 0)
    {h : ℕ → ℝ} {Y : ℕ → F} {hmax : ℝ} {N n : ℕ} (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax)
    (hb : meshNode a h N ≤ b)
    (hY : ∀ k < N, Y (k + 1) = Y k + h k • f (meshNode a h (k + 1)) (Y (k + 1)))
    (hn : n ≤ N) :
    ‖y (meshNode a h n) - Y n‖ ≤ ‖y a - Y 0‖ + M * hmax / 2 * (meshNode a h n - a) := by
  have herr := implicitEuler_error_le_of_oneSidedLipschitz (μ := 0) hy hM
    (fun r hr u v ↦ by simpa only [zero_mul] using hf r hr u v)
    (fun k hk ↦ ⟨(hh k hk).1, by simp⟩) hb hY hn
  simp only [mul_zero, sub_zero, inv_one, prod_const_one, one_mul, mul_one] at herr
  refine herr.trans ((add_le_add_iff_left _).2 ?_)
  rw [meshNode_sub_self, mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  have hk' := (hh k ((mem_range.1 hk).trans_le hn))
  calc (M : ℝ) / 2 * h k ^ 2 = M / 2 * (h k * h k) := by ring
    _ ≤ M / 2 * (hmax * h k) := by gcongr; exacts [hk'.1, hk'.2]
    _ = M * hmax / 2 * h k := by ring

/-! ### The implicit Euler tableau -/

/-- The **implicit Euler** tableau `A = (1)`, `b = (1)`, `c = (1)`. -/
noncomputable def implicitEuler : ButcherTableau 1 := ⟨!![1], ![1], ![1]⟩

/-- The stage matrix of the implicit Euler tableau. -/
@[simp]
theorem implicitEuler_A : implicitEuler.A = !![1] := (rfl)

/-- The weight of the implicit Euler tableau. -/
@[simp]
theorem implicitEuler_b : implicitEuler.b = ![1] := (rfl)

/-- The node of the implicit Euler tableau. -/
@[simp]
theorem implicitEuler_c : implicitEuler.c = ![1] := (rfl)

section Tableau

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : ℝ → E → E} {t h : ℝ} {u : E}

/-- The stage equation of the implicit Euler tableau is `k = f (t + h) (u + h • k)`. -/
theorem implicitEuler_isStage_iff {k : Fin 1 → E} :
    implicitEuler.IsStage f t u h k ↔ k 0 = f (t + h) (u + h • k 0) := by
  simp [ButcherTableau.isStage_iff, Fin.forall_fin_one]

/-- If the stage equation of the implicit Euler tableau has exactly one solution, the increment
`Φ` solves `Φ = f (t + h) (u + h • Φ)`. -/
theorem implicitEuler_increment_eq (hk : ∃! k, implicitEuler.IsStage f t u h k) :
    implicitEuler.increment f t u h = f (t + h) (u + h • implicitEuler.increment f t u h) := by
  have hs := implicitEuler_isStage_iff.mp (ButcherTableau.isStage_stages hk)
  simpa [ButcherTableau.increment_def] using hs

/-- If the stage equation of the implicit Euler tableau has exactly one solution, the step
`z = u + h • Φ` solves the implicit Euler equation `z = u + h • f (t + h) z`. -/
theorem implicitEuler_step_eq (hk : ∃! k, implicitEuler.IsStage f t u h k) :
    u + h • implicitEuler.increment f t u h =
      u + h • f (t + h) (u + h • implicitEuler.increment f t u h) := by
  rw [← implicitEuler_increment_eq hk]

end Tableau

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {L : ℝ≥0}

/-- The absolute row sum of the matrix of the implicit Euler tableau is `1`. -/
theorem implicitEuler_sum_abs_A_le (i : Fin 1) : ∑ j, |implicitEuler.A i j| ≤ 1 := by
  simp [Fin.fin_one_eq_zero i]

/-- On a complete space, if `f` is `L`-Lipschitz in the state and `|h| L < 1`, the stage equation
of the implicit Euler tableau has exactly one solution. -/
theorem implicitEuler_existsUnique_isStage [CompleteSpace E] (hf : ∀ r, LipschitzWith L (f r))
    {h : ℝ} (hhL : |h| * L < 1) (t : ℝ) (u : E) : ∃! k, implicitEuler.IsStage f t u h k :=
  ButcherTableau.existsUnique_isStage implicitEuler_sum_abs_A_le hf (by rwa [mul_one]) t u

/-- **The defect of the implicit Euler method.** On a complete space, let `y` solve
`y' = f (t, y)` on `[a, b]`, let `f` be `L`-Lipschitz in the state and let `y'` be `M₂`-Lipschitz
on `[a, b]`. For `a ≤ t`, `0 ≤ h`, `t + h ≤ b` and `h L < 1`, the defect of the implicit Euler
method is at most `M₂ h² / (2 (1 - h L))`. -/
theorem implicitEuler_defect_le [CompleteSpace E] {y : ℝ → E} {a b t h : ℝ} {M₂ : ℝ≥0}
    (hy : IsIntegralCurveOn y f (Icc a b)) (hf : ∀ r, LipschitzWith L (f r))
    (hM₂ : LipschitzOnWith M₂ (fun r ↦ f r (y r)) (Icc a b)) (ht : a ≤ t) (hh : 0 ≤ h)
    (hth : t + h ≤ b) (hL : h * L < 1) :
    ‖oneStepDefect (implicitEuler.increment f) y t h‖ ≤ M₂ * h ^ 2 / (2 * (1 - h * L)) := by
  have hinc := implicitEuler_increment_eq
    (implicitEuler_existsUnique_isStage hf (by rwa [abs_of_nonneg hh]) t (y t))
  set D := oneStepDefect (implicitEuler.increment f) y t h with hD
  have hR := norm_sub_sub_smul_apply_add_le hy hM₂ ⟨ht, by linarith⟩ ⟨by linarith, hth⟩
  -- The numerical value `y t + h • Φ` is `y (t + h) - D`, so the defect is the residual plus `h`
  -- times the difference of the field at `y (t + h)` and at `y (t + h) - D`.
  have hnum : y (t + h) - D = y t + h • implicitEuler.increment f t (y t) h := by
    rw [hD, oneStepDefect_def]
    abel
  have heq : D = (y (t + h) - y t - h • f (t + h) (y (t + h))) +
      h • (f (t + h) (y (t + h)) - f (t + h) (y (t + h) - D)) := by
    rw [hnum, ← hinc, hD, oneStepDefect_def]
    module
  have hlip : ‖f (t + h) (y (t + h)) - f (t + h) (y (t + h) - D)‖ ≤ L * ‖D‖ := by
    simpa using (hf (t + h)).norm_sub_le (y (t + h)) (y (t + h) - D)
  have hle : ‖D‖ ≤ M₂ / 2 * h ^ 2 + h * (L * ‖D‖) := by
    calc ‖D‖ = ‖(y (t + h) - y t - h • f (t + h) (y (t + h))) +
          h • (f (t + h) (y (t + h)) - f (t + h) (y (t + h) - D))‖ := congrArg _ heq
      _ ≤ M₂ / 2 * h ^ 2 + h * (L * ‖D‖) := by
        refine (norm_add_le _ _).trans (add_le_add hR ?_)
        rw [norm_smul, Real.norm_of_nonneg hh]
        gcongr
  rw [le_div_iff₀ (by nlinarith)]
  nlinarith

/-- **The global error of the implicit Euler method.** On a complete space, let `y` solve
`y' = f (t, y)` on `[a, b]`, let `f` be `L`-Lipschitz in the state and let `y'` be `M₂`-Lipschitz
on `[a, b]`. On every mesh from `a` with steps in `[0, hmax]`, `hmax L < 1`, and last node
`t_N ≤ b`, the numerical solution from `y₀` satisfies, for `n ≤ N`,
`‖y (t_n) - Y n‖ ≤ gronwallBound ‖y a - y₀‖ (L / (1 - hmax L)) (M₂ hmax / (2 (1 - hmax L)))
(t_n - a)`. -/
theorem implicitEuler_error_le [CompleteSpace E] {y : ℝ → E} {a b : ℝ} {M₂ : ℝ≥0}
    (hy : IsIntegralCurveOn y f (Icc a b)) (hf : ∀ r, LipschitzWith L (f r))
    (hM₂ : LipschitzOnWith M₂ (fun r ↦ f r (y r)) (Icc a b)) (y₀ : E) {h : ℕ → ℝ} {hmax : ℝ}
    {N n : ℕ} (hsmall : hmax * L < 1) (hh : ∀ k < N, 0 ≤ h k ∧ h k ≤ hmax)
    (hb : meshNode a h N ≤ b) (hn : n ≤ N) :
    ‖y (meshNode a h n) - oneStepSeq (implicitEuler.increment f) a h y₀ n‖ ≤
      gronwallBound ‖y a - y₀‖ (L / (1 - hmax * L)) (M₂ * hmax / (2 * (1 - hmax * L)))
        (meshNode a h n - a) := by
  have herr := ButcherTableau.norm_sub_oneStepSeq_increment_le implicitEuler_sum_abs_A_le hf
    (p := 1) (C := M₂ / (2 * (1 - hmax * L))) (by rwa [mul_one]) y₀ hh hb
    (fun t s ht hs hsh hts ↦ by
      have hsL : s * L ≤ hmax * L := by gcongr
      refine (implicitEuler_defect_le hy hf hM₂ ht hs hts (hsL.trans_lt hsmall)).trans ?_
      rw [div_mul_eq_mul_div, mul_comm (M₂ : ℝ), div_le_div_iff₀ (by nlinarith) (by positivity)]
      have : 0 ≤ M₂ * s ^ 2 := by positivity
      nlinarith) hn
  convert herr using 2
  · simp
  · simp
    ring

end TauCeti
