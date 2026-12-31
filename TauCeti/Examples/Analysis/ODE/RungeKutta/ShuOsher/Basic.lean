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
import Mathlib.Tactic.Module

/-!
# Checks for strong stability preserving Shu–Osher forms

These examples test `TauCeti.ShuOsherForm.IsSSPWith`, the Shu–Osher theorem
`TauCeti.ShuOsherForm.convex_le_of_isSSPWith` and the barrier
`TauCeti.ShuOsherForm.le_of_coeff_eq_inv_factorial`.

* Composing equal Euler substeps or adding a final weighted average gives families of
  first- and second-order methods with explicit SSP coefficients. Their stability polynomials
  and optimality are proved in `ShuOsher.Sharpness`.
* The three-stage method with rows `α = (1), (3/4, 1/4), (1/3, 0, 2/3)` and
  `β = (1), (0, 1/4), (0, 0, 2/3)` has coefficient `1`.
* The hypothesis `0 ≤ r` of the Shu–Osher theorem is needed: forward Euler has coefficient `-1`;
  with `F = id` on `ℝ`, `φ = ‖·‖` and `τ = -1` a forward Euler step of size `τ` does not increase
  `φ` and `h = 1 ≤ r τ`, but the step from `1` is `2`.
* The hypothesis `h ≤ r τ` is needed: for forward Euler, `F u = -u` on `ℝ`, `φ = ‖·‖` and
  `τ = 2`, a forward Euler step of size `τ` does not increase `φ`, but the step of size `h = 3`
  from `1` is `-2`.
* The hypothesis `1 ≤ p` of the barrier is needed: the one-stage method `Y 1 = Y 0` has
  stability polynomial `1`, whose constant coefficient is `1 / 0!`, and every coefficient `r`.

These methods are described in Gottlieb, *On high order strong stability preserving Runge–Kutta
and multi step time discretizations*, J. Sci. Comput. **25** (2005), 105–128, Section 2.3, p. 115.
-/

public section

namespace TauCeti.Examples.ShuOsherForm

open TauCeti TauCeti.ShuOsherForm Polynomial Set
open scoped Function

/-! ### Euler substeps and their final average -/

/-- Compose `s` Euler substeps of size `h / r`, with weight `a` on the initial value in the final
average. The two contributions to the final row can use the same stage when `s = 1`. -/
private noncomputable def eulerWithFinalAverage (s : ℕ) (r a : ℝ) : ShuOsherForm s where
  α i j := (if j = 0 then (if (i : ℕ) + 1 = s then a else 0) else 0) +
    (if j = Fin.last i.val then 1 - (if (i : ℕ) + 1 = s then a else 0) else 0)
  β i j := if j = Fin.last i.val then (1 - (if (i : ℕ) + 1 = s then a else 0)) / r else 0

private theorem eulerWithFinalAverage_isSSPWith {s : ℕ} {r a : ℝ}
    (hr : 0 ≤ r) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (eulerWithFinalAverage s r a).IsSSPWith r := by
  have ha (i : Fin s) : (if (i : ℕ) + 1 = s then a else 0) ≤ 1 := by split <;> linarith
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp [eulerWithFinalAverage, Finset.sum_add_distrib]
  · simp only [eulerWithFinalAverage]
    split
    · exact div_nonneg (sub_nonneg.mpr (ha i)) hr
    · exact le_rfl
  · have hj : 0 ≤ (if j = 0 then (if (i : ℕ) + 1 = s then a else 0) else 0) := by
      split
      · split <;> positivity
      · exact le_rfl
    simp only [eulerWithFinalAverage]
    split
    · obtain rfl | hr := hr.eq_or_lt
      · simpa using add_nonneg hj (sub_nonneg.mpr (ha i))
      · rw [mul_div_cancel₀ _ hr.ne']
        exact le_add_of_nonneg_left hj
    · simpa only [mul_zero, add_zero] using hj

private theorem stages_last_eulerWithFinalAverage {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : ℕ} (r a : ℝ) (F : V → V) (h : ℝ) (u : V) :
    (eulerWithFinalAverage s r a).stages F h u s =
      a • u + (1 - a) • (fun v ↦ v + (h / r) • F v)^[s] u := by
  let step : V → V := fun v ↦ v + (h / r) • F v
  let Y : ℕ → V := fun i ↦ if i = s then a • u + (1 - a) • step^[i] u else step^[i] u
  have hY₀ : Y 0 = u := by
    by_cases hs : s = 0
    · simp [Y, hs, ← add_smul]
    · simp [Y, Ne.symm hs]
  have hY : (eulerWithFinalAverage s r a).IsStages F h u Y := by
    refine ⟨hY₀, fun i ↦ ?_⟩
    have hYi : Y i = step^[i.val] u := by simp [Y, i.isLt.ne]
    simp only [eulerWithFinalAverage, add_smul, ite_smul, zero_smul, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_zero,
      Fin.val_last, hY₀, hYi]
    by_cases hlast : (i : ℕ) + 1 = s
    · simp only [Y, ite_eq_left hlast, Function.iterate_succ_apply', step, div_eq_mul_inv]
      module
    · simp [Y, hlast, Function.iterate_succ_apply', step, div_eq_mul_inv]
  simpa only [Y, ite_true] using (hY.eq_stages (i := s) le_rfl).symm

/-- The composition of `s` equal forward Euler substeps of size `h / s`. -/
noncomputable def eulerSubsteps (s : ℕ) : ShuOsherForm s :=
  eulerWithFinalAverage s s 0

/-- For `n + 2` stages, take `n + 2` forward Euler substeps of size `h / (n + 1)` and give the
initial value weight `1 / (n + 2)` in the final average. -/
noncomputable def secondOrderEulerSubsteps (n : ℕ) : ShuOsherForm (n + 2) :=
  eulerWithFinalAverage (n + 2) (n + 1 : ℝ) (1 / (n + 2 : ℝ))

/-- Each Euler substep uses only the preceding stage value, with weight one. -/
@[simp]
theorem eulerSubsteps_α {s : ℕ} (i : Fin s) (j : Fin (i.val + 1)) :
    (eulerSubsteps s).α i j = if j = Fin.last i.val then 1 else 0 := by
  simp [eulerSubsteps, eulerWithFinalAverage]

/-- Each Euler substep evaluates the field only at the preceding stage, with weight `1 / s`. -/
@[simp]
theorem eulerSubsteps_β {s : ℕ} (i : Fin s) (j : Fin (i.val + 1)) :
    (eulerSubsteps s).β i j = if j = Fin.last i.val then 1 / (s : ℝ) else 0 := by
  simp [eulerSubsteps, eulerWithFinalAverage]

/-- The value weights use only the preceding stage before the final row. The final row assigns
weight `1 / (n + 2)` to the initial value and the remaining weight to the preceding stage. -/
@[simp]
theorem secondOrderEulerSubsteps_α {n : ℕ} (i : Fin (n + 2)) (j : Fin (i.val + 1)) :
    (secondOrderEulerSubsteps n).α i j =
      if (i : ℕ) + 1 = n + 2 then
        (if j = 0 then 1 / (n + 2 : ℝ) else 0) +
          (if j = Fin.last i.val then 1 - 1 / (n + 2 : ℝ) else 0)
      else if j = Fin.last i.val then 1 else 0 := by
  by_cases hi : (i : ℕ) + 1 = n + 2 <;>
    simp only [secondOrderEulerSubsteps, eulerWithFinalAverage, hi, ite_true, ite_false,
      ite_self, zero_add, sub_zero]

/-- The field weight on the preceding stage is `1 / (n + 1)` before the final row and
`1 / (n + 2)` in the final row. All other field weights are zero. -/
@[simp]
theorem secondOrderEulerSubsteps_β {n : ℕ} (i : Fin (n + 2)) (j : Fin (i.val + 1)) :
    (secondOrderEulerSubsteps n).β i j =
      if j = Fin.last i.val then
        (if (i : ℕ) + 1 = n + 2 then 1 / (n + 2 : ℝ) else 1 / (n + 1 : ℝ))
      else 0 := by
  by_cases hi : (i : ℕ) + 1 = n + 2
  · have hn₁ : (n + 1 : ℝ) ≠ 0 := by positivity
    have hn₂ : (n + 2 : ℝ) ≠ 0 := by positivity
    have hβ : (1 - 1 / (n + 2 : ℝ)) / (n + 1 : ℝ) = 1 / (n + 2 : ℝ) := by
      field_simp
      ring
    simp only [secondOrderEulerSubsteps, eulerWithFinalAverage, hi, ite_true, hβ]
  · simp only [secondOrderEulerSubsteps, eulerWithFinalAverage, hi, ite_false, sub_zero]

/-- The `s`-fold Euler method has SSP coefficient `s`. -/
theorem eulerSubsteps_isSSPWith (s : ℕ) : (eulerSubsteps s).IsSSPWith s :=
  eulerWithFinalAverage_isSSPWith (Nat.cast_nonneg s) le_rfl zero_le_one

/-- The `n + 2`-stage second-order method has SSP coefficient `n + 1`. -/
theorem secondOrderEulerSubsteps_isSSPWith (n : ℕ) :
    (secondOrderEulerSubsteps n).IsSSPWith (n + 1 : ℝ) :=
  eulerWithFinalAverage_isSSPWith (by positivity) (by positivity)
    (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))

/-- The output of the `s`-fold Euler method is the result of `s` forward Euler substeps. -/
theorem eulerSubsteps_stages_last {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : ℕ) (F : V → V) (h : ℝ) (u : V) :
    (eulerSubsteps s).stages F h u s = (fun v ↦ v + (h / s) • F v)^[s] u := by
  simpa [eulerSubsteps] using stages_last_eulerWithFinalAverage (s := s) s 0 F h u

/-- The output of the `n + 2`-stage second-order method is the average of the initial value and
the result of `n + 2` forward Euler substeps. -/
theorem secondOrderEulerSubsteps_stages_last {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (F : V → V) (h : ℝ) (u : V) :
    (secondOrderEulerSubsteps n).stages F h u (n + 2) =
      (1 / (n + 2 : ℝ)) • u +
        (1 - 1 / (n + 2 : ℝ)) • (fun v ↦ v + (h / (n + 1 : ℝ)) • F v)^[n + 2] u :=
  stages_last_eulerWithFinalAverage _ _ _ _ _

/-! ### The three-stage third-order method -/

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

/-! ### The hypotheses cannot be dropped -/

/-- The Shu–Osher theorem fails without `0 ≤ r`: forward Euler has coefficient `-1`, and with
`F = id`, `φ = ‖·‖`, `τ = -1` and `h = 1` its step from `1` is `2`. -/
theorem not_forall_convex_le_of_isSSPWith_without_nonneg :
    ¬ ∀ (φ F : ℝ → ℝ) (r τ h u : ℝ) (Y : ℕ → ℝ), ConvexOn ℝ univ φ →
      (∀ v, φ (v + τ • F v) ≤ φ v) → (eulerSubsteps 1).IsSSPWith r → 0 ≤ h → h ≤ r * τ →
        (eulerSubsteps 1).IsStages F h u Y → φ (Y 1) ≤ φ u := by
  intro H
  have hY : (eulerSubsteps 1).IsStages id 1 1 fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 2 := by
    refine ⟨by simp, fun i ↦ ?_⟩
    fin_cases i
    norm_num [Fin.sum_univ_succ]
  have hm : (eulerSubsteps 1).IsSSPWith (-1) := by
    refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i
      norm_num
    · fin_cases i
      fin_cases j
      norm_num
    · fin_cases i
      fin_cases j
      norm_num
  have := H norm id (-1) (-1) 1 1 _ convexOn_univ_norm (fun v ↦ by simp) hm
    zero_le_one (by norm_num) hY
  norm_num at this

/-- The Shu–Osher theorem fails without `h ≤ r τ`: for forward Euler, `F u = -u`, `φ = ‖·‖`
and `τ = 2`, the step of size `3` from `1` is `-2`. -/
theorem not_forall_convex_le_of_isSSPWith_without_le_mul :
    ¬ ∀ (φ F : ℝ → ℝ) (r τ h u : ℝ) (Y : ℕ → ℝ), ConvexOn ℝ univ φ →
      (∀ v, φ (v + τ • F v) ≤ φ v) → (eulerSubsteps 1).IsSSPWith r → 0 ≤ r → 0 ≤ h →
        (eulerSubsteps 1).IsStages F h u Y → φ (Y 1) ≤ φ u := by
  intro H
  have hY : (eulerSubsteps 1).IsStages (fun x ↦ -x) 3 1
      fun n : ℕ ↦ if n = 0 then (1 : ℝ) else -2 := by
    refine ⟨by simp, fun i ↦ ?_⟩
    fin_cases i
    norm_num [Fin.sum_univ_succ]
  have hFE : ∀ v : ℝ, ‖v + (2 : ℝ) • -v‖ ≤ ‖v‖ := fun v ↦ by
    rw [smul_eq_mul, show v + 2 * -v = -v by ring, norm_neg]
  have := H norm (fun x ↦ -x) 1 2 3 1 _ convexOn_univ_norm hFE
    (by simpa using eulerSubsteps_isSSPWith 1) zero_le_one (by norm_num) hY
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
