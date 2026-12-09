/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ShuOsher
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Checks for strong stability preserving Shu–Osher forms

These examples test `TauCeti.ShuOsherForm.IsSSPWith`, the Shu–Osher theorem
`TauCeti.ShuOsherForm.convex_le_of_isSSPWith` and the barrier
`TauCeti.ShuOsherForm.le_of_coeff_eq_inv_factorial`.

* Forward Euler `Y 1 = u + h F u` has coefficient `1`, and so do Heun's method
  `Y 1 = u + h F u`, `Y 2 = u / 2 + (Y 1 + h F (Y 1)) / 2` and the three-stage method with rows
  `α = (1), (3/4, 1/4), (1/3, 0, 2/3)` and `β = (1), (0, 1/4), (0, 0, 2/3)`.
* The stability polynomial of Heun's method is `1 + X + X² / 2`, of order `2`, so the barrier
  gives `r ≤ 1` for every coefficient `r` of Heun's method: the coefficient `1` is optimal.
* The hypothesis `0 ≤ r` of the Shu–Osher theorem is needed: forward Euler has coefficient `-1`;
  with `F = id` on `ℝ`, `φ = ‖·‖` and `τ = -1` a forward Euler step of size `τ` does not increase
  `φ` and `h = 1 ≤ r τ`, but the step from `1` is `2`.
* The hypothesis `h ≤ r τ` is needed: for forward Euler, `F u = -u` on `ℝ`, `φ = ‖·‖` and
  `τ = 2`, a forward Euler step of size `τ` does not increase `φ`, but the step of size `h = 3`
  from `1` is `-2`.
* The hypothesis `1 ≤ p` of the barrier is needed: the one-stage method `Y 1 = Y 0` has
  stability polynomial `1`, whose constant coefficient is `1 / 0!`, and every coefficient `r`.
-/

public section

namespace TauCeti.Examples.ShuOsherForm

open TauCeti TauCeti.ShuOsherForm Polynomial Set

/-! ### Forward Euler, Heun's method and the three-stage third-order method -/

/-- Forward Euler in Shu–Osher form: `Y 1 = Y 0 + h F (Y 0)`. -/
def forwardEuler : ShuOsherForm 1 := ⟨fun _ _ ↦ 1, fun _ _ ↦ 1⟩

/-- Forward Euler has coefficient `1`. -/
theorem forwardEuler_isSSPWith_one : forwardEuler.IsSSPWith 1 := by
  refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> simp [forwardEuler]

/-- Heun's method in Shu–Osher form: `Y 1 = Y 0 + h F (Y 0)` and
`Y 2 = Y 0 / 2 + (Y 1 + h F (Y 1)) / 2`. -/
noncomputable def heun : ShuOsherForm 2 where
  α i _ := if (i : ℕ) = 0 then 1 else 1 / 2
  β i j := if (i : ℕ) = 0 then 1 else if (j : ℕ) = 0 then 0 else 1 / 2

/-- Heun's method has coefficient `1`. -/
theorem heun_isSSPWith_one : heun.IsSSPWith 1 := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> norm_num [heun, Fin.sum_univ_succ]
  · fin_cases i <;> fin_cases j <;> norm_num [heun]
  · fin_cases i <;> fin_cases j <;> norm_num [heun]

/-- The three-stage third-order method in Shu–Osher form, with rows
`α = (1), (3/4, 1/4), (1/3, 0, 2/3)` and `β = (1), (0, 1/4), (0, 0, 2/3)`. -/
noncomputable def sspRK3 : ShuOsherForm 3 where
  α i j :=
    if (i : ℕ) = 0 then 1
    else if (i : ℕ) = 1 then (if (j : ℕ) = 0 then 3 / 4 else 1 / 4)
    else if (j : ℕ) = 0 then 1 / 3 else if (j : ℕ) = 1 then 0 else 2 / 3
  β i j :=
    if (j : ℕ) = i then (if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 1 / 4 else 2 / 3)
    else 0

/-- The three-stage third-order method has coefficient `1`. -/
theorem sspRK3_isSSPWith_one : sspRK3.IsSSPWith 1 := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> norm_num [sspRK3, Fin.sum_univ_succ]
  · fin_cases i <;> fin_cases j <;> norm_num [sspRK3]
  · fin_cases i <;> fin_cases j <;> norm_num [sspRK3]

/-! ### The barrier is attained by Heun's method -/

/-- The stages of Heun's method for `F q = X * q`, `h = 1` and `u = 1`:
`1`, `1 + X` and the stability polynomial `1 + X + X² / 2`. -/
noncomputable def heunStages (n : ℕ) : ℝ[X] :=
  if n = 0 then 1 else if n = 1 then 1 + X else 1 + X + C (1 / 2) * X ^ 2

/-- `heunStages` are the stages of Heun's method for `F q = X * q`, `h = 1` and `u = 1`. -/
theorem heun_isStages : heun.IsStages (fun q ↦ X * q) 1 1 heunStages := by
  refine ⟨by simp [heunStages], fun i ↦ ?_⟩
  fin_cases i
  · simp [heunStages, heun]
  · simp only [heunStages, heun, Fin.sum_univ_succ, Fin.sum_univ_zero]
    have h2 : (C (1 / 2) : ℝ[X]) * 2 = 1 := by
      rw [← map_ofNat C 2, ← C_mul]
      norm_num
    simp only [Polynomial.smul_eq_C_mul]
    norm_num
    linear_combination -(X + 1) * h2

/-- The stability polynomial of Heun's method agrees with the exponential series to order
`2`. -/
theorem heunStages_coeff {q : ℕ} (hq : q ≤ 2) :
    (heunStages 2).coeff q = 1 / (q.factorial : ℝ) := by
  interval_cases q <;> simp [heunStages, coeff_X, coeff_one, coeff_X_pow]

/-- Every coefficient of Heun's method is at most `1`; with `heun_isSSPWith_one`, the barrier
`r ≤ s + 1 - p` is attained. -/
theorem le_one_of_heun_isSSPWith {r : ℝ} (hm : heun.IsSSPWith r) : r ≤ 1 := by
  have := le_of_coeff_eq_inv_factorial hm heun_isStages (p := 2) (by norm_num)
    fun q hq ↦ heunStages_coeff hq
  norm_num at this
  exact this

/-! ### The hypotheses cannot be dropped -/

/-- The Shu–Osher theorem fails without `0 ≤ r`: forward Euler has coefficient `-1`, and with
`F = id`, `φ = ‖·‖`, `τ = -1` and `h = 1` its step from `1` is `2`. -/
theorem not_forall_convex_le_of_isSSPWith_without_nonneg :
    ¬ ∀ (φ F : ℝ → ℝ) (r τ h u : ℝ) (Y : ℕ → ℝ), ConvexOn ℝ univ φ →
      (∀ v, φ (v + τ • F v) ≤ φ v) → forwardEuler.IsSSPWith r → 0 ≤ h → h ≤ r * τ →
        forwardEuler.IsStages F h u Y → φ (Y 1) ≤ φ u := by
  intro H
  have hY : forwardEuler.IsStages id 1 1 fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 2 := by
    refine ⟨by simp, fun i ↦ ?_⟩
    fin_cases i
    norm_num [forwardEuler]
  have hm : forwardEuler.IsSSPWith (-1) := by
    refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> norm_num [forwardEuler]
  have := H norm id (-1) (-1) 1 1 _ convexOn_univ_norm (fun v ↦ by simp) hm
    zero_le_one (by norm_num) hY
  norm_num at this

/-- The Shu–Osher theorem fails without `h ≤ r τ`: for forward Euler, `F u = -u`, `φ = ‖·‖`
and `τ = 2`, the step of size `3` from `1` is `-2`. -/
theorem not_forall_convex_le_of_isSSPWith_without_le_mul :
    ¬ ∀ (φ F : ℝ → ℝ) (r τ h u : ℝ) (Y : ℕ → ℝ), ConvexOn ℝ univ φ →
      (∀ v, φ (v + τ • F v) ≤ φ v) → forwardEuler.IsSSPWith r → 0 ≤ r → 0 ≤ h →
        forwardEuler.IsStages F h u Y → φ (Y 1) ≤ φ u := by
  intro H
  have hY : forwardEuler.IsStages (fun x ↦ -x) 3 1 fun n : ℕ ↦ if n = 0 then (1 : ℝ) else -2 := by
    refine ⟨by simp, fun i ↦ ?_⟩
    fin_cases i
    norm_num [forwardEuler]
  have hFE : ∀ v : ℝ, ‖v + (2 : ℝ) • -v‖ ≤ ‖v‖ := fun v ↦ by
    rw [smul_neg, two_smul, neg_add, ← add_assoc, add_neg_cancel, zero_add, norm_neg]
  have := H norm (fun x ↦ -x) 1 2 3 1 _ convexOn_univ_norm hFE
    forwardEuler_isSSPWith_one zero_le_one (by norm_num) hY
  norm_num at this

/-- The one-stage method `Y 1 = Y 0`, with stability polynomial `1`. -/
def constant : ShuOsherForm 1 := ⟨fun _ _ ↦ 1, fun _ _ ↦ 0⟩

/-- The barrier fails without `1 ≤ p`: the method `constant` has every coefficient `r`, and its
stability polynomial `1` agrees with the exponential series to order `0`. -/
theorem not_forall_le_of_coeff_eq_inv_factorial_without_one_le :
    ¬ ∀ (r : ℝ) (Y : ℕ → ℝ[X]) (p : ℕ), constant.IsSSPWith r →
      constant.IsStages (fun q ↦ X * q) 1 1 Y →
        (∀ q ≤ p, (Y 1).coeff q = 1 / (q.factorial : ℝ)) → r ≤ (1 : ℝ) + 1 - p := by
  intro H
  have hm : constant.IsSSPWith 3 := by
    refine ⟨fun _ ↦ ?_, fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩ <;> norm_num [constant]
  have hY : constant.IsStages (fun q ↦ X * q) 1 1 fun _ ↦ (1 : ℝ[X]) := by
    refine ⟨rfl, fun i ↦ ?_⟩
    fin_cases i
    simp [constant]
  have := H 3 _ 0 hm hY fun q hq ↦ by
    obtain rfl : q = 0 := Nat.le_zero.mp hq
    simp
  norm_num at this

end TauCeti.Examples.ShuOsherForm
