/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ShuOsher
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.IntervalCases
import TauCeti.Algebra.Polynomial.Binomial

/-!
# Sharpness of the SSP coefficient barrier at linear orders one and two

The composition of `s` forward Euler substeps of size `h / s` attains SSP coefficient `s`.
For `s ≥ 2`, taking substeps of size `h / (s - 1)` and averaging the result with the initial
value, with weight `1 / s` on the initial value, gives a method with SSP coefficient `s - 1`.
The respective stability polynomials agree with the exponential series through the linear
and quadratic terms. Thus both families attain the bound in
`TauCeti.ShuOsherForm.le_of_coeff_eq_inv_factorial`.

`eulerSubsteps 1` is forward Euler, and `secondOrderEulerSubsteps 0` is Heun's method.

These methods are described in Gottlieb, *On high order strong stability preserving Runge–Kutta
and multi step time discretizations*, J. Sci. Comput. **25** (2005), 105–128, Section 2.3, p. 115.
-/

public section

namespace TauCeti.Examples.ShuOsherForm

open TauCeti Polynomial
open scoped Function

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
    · simp only [Y, ite_eq_left hlast, Function.iterate_succ_apply', step, smul_add, smul_smul,
        mul_div_left_comm _ h r, add_assoc]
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

private theorem eulerWithFinalAverage_stabilityPolynomial {s : ℕ} (r a : ℝ) :
    (eulerWithFinalAverage s r a).stages (fun p ↦ X * p) 1 1 s =
      C a + C (1 - a) * (1 + C (1 / r) * X) ^ s := by
  have heq : (fun p : ℝ[X] ↦ p + (1 / r) • (X * p)) = ((1 + C (1 / r) * X) • ·) := by
    funext p
    simp only [smul_eq_C_mul, smul_eq_mul, add_mul, one_mul, mul_assoc]
  rw [stages_last_eulerWithFinalAverage, heq, smul_iterate_apply]
  simp only [smul_eq_C_mul, smul_eq_mul, mul_one]

/-- The stability polynomial of `s` equal Euler substeps is `(1 + X / s)^s`. -/
theorem eulerSubsteps_stabilityPolynomial (s : ℕ) :
    (eulerSubsteps s).stages (fun p ↦ X * p) 1 1 s = (1 + C (1 / (s : ℝ)) * X) ^ s := by
  simpa [eulerSubsteps] using eulerWithFinalAverage_stabilityPolynomial (s := s) s 0

/-- The stability polynomial of the `n + 2`-stage second-order method is the weighted sum of
`1` and `(1 + X / (n + 1))^(n + 2)`. -/
theorem secondOrderEulerSubsteps_stabilityPolynomial (n : ℕ) :
    (secondOrderEulerSubsteps n).stages (fun p ↦ X * p) 1 1 (n + 2) =
      C (1 / (n + 2 : ℝ)) +
        C (1 - 1 / (n + 2 : ℝ)) * (1 + C (1 / (n + 1 : ℝ)) * X) ^ (n + 2) :=
  eulerWithFinalAverage_stabilityPolynomial _ _

-- Heun's stability polynomial in expanded form.
example : (secondOrderEulerSubsteps 0).stages (fun p ↦ X * p) 1 1 2 =
    1 + X + C (1 / 2 : ℝ) * X ^ 2 := by
  rw [secondOrderEulerSubsteps_stabilityPolynomial]
  norm_num
  have hhalf : C (1 / 2 : ℝ) + C (1 / 2 : ℝ) = 1 := by
    rw [← map_add]
    norm_num
  linear_combination (1 + X) * hhalf

private theorem eulerWithFinalAverage_coeff {s : ℕ} (r a : ℝ) (q : ℕ) :
    ((eulerWithFinalAverage s r a).stages (fun p ↦ X * p) 1 1 s).coeff q =
      (if q = 0 then a else 0) + (1 - a) * ((s.choose q : ℝ) * (1 / r) ^ q) := by
  have hpow : ((1 + C (1 / r) * X) ^ s).coeff q = (s.choose q : ℝ) * (1 / r) ^ q := by
    rw [← C_1, coeff_C_add_C_mul_X_pow, one_pow, mul_one]
  rw [eulerWithFinalAverage_stabilityPolynomial, coeff_add, coeff_C_mul, coeff_C, hpow]

/-- The stability polynomial of the `s`-fold Euler method agrees with the exponential series
through degree one whenever there is at least one substep. -/
theorem eulerSubsteps_coeff {s q : ℕ} (hs : 0 < s) (hq : q ≤ 1) :
    ((eulerSubsteps s).stages (fun p ↦ X * p) 1 1 s).coeff q = 1 / (q.factorial : ℝ) := by
  rw [eulerSubsteps, eulerWithFinalAverage_coeff]
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  interval_cases q <;> simp [hs']

/-- The stability polynomial of the `n + 2`-stage second-order method agrees with the exponential
series through degree two. -/
theorem secondOrderEulerSubsteps_coeff (n : ℕ) {q : ℕ} (hq : q ≤ 2) :
    ((secondOrderEulerSubsteps n).stages (fun p ↦ X * p) 1 1 (n + 2)).coeff q =
      1 / (q.factorial : ℝ) := by
  rw [secondOrderEulerSubsteps, eulerWithFinalAverage_coeff]
  have hn₁ : (n + 1 : ℝ) ≠ 0 := by positivity
  have hn₂ : (n + 2 : ℝ) ≠ 0 := by positivity
  interval_cases q <;>
    norm_num [Nat.cast_choose_two] <;> field_simp <;> ring

/-- For a positive number of equal Euler substeps, the SSP coefficient cannot exceed the
number of substeps. -/
theorem le_of_eulerSubsteps_isSSPWith {s : ℕ} (hs : 0 < s) {r : ℝ}
    (hr : (eulerSubsteps s).IsSSPWith r) : r ≤ s := by
  have h := TauCeti.ShuOsherForm.le_of_coeff_eq_inv_factorial hr
    ((eulerSubsteps s).isStages_stages _ 1 1)
    (p := 1) le_rfl fun _ hq ↦ eulerSubsteps_coeff hs hq
  simpa using h

/-- For the `n + 2`-stage second-order method, the SSP coefficient cannot exceed `n + 1`. -/
theorem le_of_secondOrderEulerSubsteps_isSSPWith {n : ℕ} {r : ℝ}
    (hr : (secondOrderEulerSubsteps n).IsSSPWith r) : r ≤ (n + 1 : ℝ) := by
  have h := TauCeti.ShuOsherForm.le_of_coeff_eq_inv_factorial hr
    ((secondOrderEulerSubsteps n).isStages_stages _ 1 1)
    (p := 2) (by decide) fun _ hq ↦ secondOrderEulerSubsteps_coeff n hq
  push_cast at h
  linarith

end TauCeti.Examples.ShuOsherForm
