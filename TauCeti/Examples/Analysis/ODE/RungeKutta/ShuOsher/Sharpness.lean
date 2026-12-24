/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.RungeKutta.ShuOsher
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.IntervalCases

/-!
# Sharpness of the SSP coefficient barrier at linear orders one and two

The composition of `s` forward Euler substeps of size `h / s` attains SSP coefficient `s`.
For `s ≥ 2`, taking substeps of size `h / (s - 1)` and averaging the result with the initial
value, with weight `1 / s` on the initial value, gives a method with SSP coefficient `s - 1`.
The respective stability polynomials agree with the exponential series through the linear
and quadratic terms. Thus both families attain the bound in
`TauCeti.ShuOsherForm.le_of_coeff_eq_inv_factorial`.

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
    (hr : 0 < r) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    (eulerWithFinalAverage s r a).IsSSPWith r := by
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp [eulerWithFinalAverage, Finset.sum_add_distrib]
  · have ha : (if (i : ℕ) + 1 = s then a else 0) ≤ 1 := by split <;> linarith
    simp only [eulerWithFinalAverage]
    split <;> positivity
  · have ha : 0 ≤ (if j = 0 then (if (i : ℕ) + 1 = s then a else 0) else 0) := by
      split
      · split <;> positivity
      · exact le_rfl
    simp only [eulerWithFinalAverage]
    split
    · rw [mul_div_cancel₀ _ hr.ne']
      exact le_add_of_nonneg_left ha
    · simpa only [mul_zero, add_zero] using ha

private theorem stages_last_eulerWithFinalAverage {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : ℕ} (hs : 0 < s) (r a : ℝ) (F : V → V) (h : ℝ) (u : V) :
    (eulerWithFinalAverage s r a).stages F h u s =
      a • u + (1 - a) • (fun v ↦ v + (h / r) • F v)^[s] u := by
  let step : V → V := fun v ↦ v + (h / r) • F v
  let Y : ℕ → V := fun i ↦ if i = s then a • u + (1 - a) • step^[i] u else step^[i] u
  have hmul (c : ℝ) : c * (h / r) = h * (c / r) := by
    simp only [div_eq_mul_inv, mul_left_comm]
  have hY₀ : Y 0 = u := by simp [Y, hs.ne]
  have hY : (eulerWithFinalAverage s r a).IsStages F h u Y := by
    refine ⟨hY₀, fun i ↦ ?_⟩
    have hYi : Y i = step^[i.val] u := by simp [Y, i.isLt.ne]
    simp only [eulerWithFinalAverage, add_smul, ite_smul, zero_smul, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fin.val_zero,
      Fin.val_last, hY₀, hYi]
    by_cases hlast : (i : ℕ) + 1 = s
    · simp only [Y, ite_eq_left hlast, Function.iterate_succ_apply', step, smul_add, smul_smul,
        hmul, add_assoc]
    · simp [Y, hlast, Function.iterate_succ_apply', step, div_eq_mul_inv]
  simpa only [Y, ite_true] using (hY.eq_stages (i := s) le_rfl).symm

/-- The composition of `s` equal forward Euler substeps of size `h / s`. -/
noncomputable def eulerSubsteps (s : ℕ) : ShuOsherForm s :=
  eulerWithFinalAverage s s 0

/-- For `n + 2` stages, take `n + 2` forward Euler substeps of size `h / (n + 1)` and give the
initial value weight `1 / (n + 2)` in the final average. -/
noncomputable def secondOrderEulerSubsteps (n : ℕ) : ShuOsherForm (n + 2) :=
  eulerWithFinalAverage (n + 2) (n + 1 : ℝ) (1 / (n + 2 : ℝ))

/-- The `s`-fold Euler method has SSP coefficient `s`. -/
theorem eulerSubsteps_isSSPWith (s : ℕ) : (eulerSubsteps s).IsSSPWith s := by
  cases s with
  | zero => exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ s => exact eulerWithFinalAverage_isSSPWith (by positivity) le_rfl zero_le_one

/-- The `n + 2`-stage second-order method has SSP coefficient `n + 1`. -/
theorem secondOrderEulerSubsteps_isSSPWith (n : ℕ) :
    (secondOrderEulerSubsteps n).IsSSPWith (n + 1 : ℝ) :=
  eulerWithFinalAverage_isSSPWith (by positivity) (by positivity)
    (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))

/-- The output of the `s`-fold Euler method is the result of `s` forward Euler substeps. -/
theorem eulerSubsteps_stages_last {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : ℕ) (F : V → V) (h : ℝ) (u : V) :
    (eulerSubsteps s).stages F h u s = (fun v ↦ v + (h / s) • F v)^[s] u := by
  cases s with
  | zero => simp
  | succ s =>
    simpa [eulerSubsteps] using
      stages_last_eulerWithFinalAverage (Nat.succ_pos s) (s + 1 : ℝ) 0 F h u

/-- The output of the `n + 2`-stage second-order method is the average of the initial value and
the result of `n + 2` forward Euler substeps. -/
theorem secondOrderEulerSubsteps_stages_last {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (F : V → V) (h : ℝ) (u : V) :
    (secondOrderEulerSubsteps n).stages F h u (n + 2) =
      (1 / (n + 2 : ℝ)) • u +
        (1 - 1 / (n + 2 : ℝ)) • (fun v ↦ v + (h / (n + 1 : ℝ)) • F v)^[n + 2] u :=
  stages_last_eulerWithFinalAverage (by omega) _ _ _ _ _

private theorem eulerWithFinalAverage_stabilityPolynomial {s : ℕ} (hs : 0 < s) (r a : ℝ) :
    (eulerWithFinalAverage s r a).stages (fun p ↦ X * p) 1 1 s =
      C a + C (1 - a) * (1 + C (1 / r) * X) ^ s := by
  have heq : (fun p : ℝ[X] ↦ p + (1 / r) • (X * p)) = ((1 + C (1 / r) * X) • ·) := by
    funext p
    simp only [smul_eq_C_mul, smul_eq_mul, add_mul, one_mul, mul_assoc]
  rw [stages_last_eulerWithFinalAverage hs, heq, smul_iterate_apply]
  simp only [smul_eq_C_mul, smul_eq_mul, mul_one]

/-- The stability polynomial of `s` equal Euler substeps is `(1 + X / s)^s`. -/
theorem eulerSubsteps_stabilityPolynomial (s : ℕ) :
    (eulerSubsteps s).stages (fun p ↦ X * p) 1 1 s = (1 + C (1 / (s : ℝ)) * X) ^ s := by
  cases s with
  | zero => simp
  | succ s =>
    simpa [eulerSubsteps] using
      eulerWithFinalAverage_stabilityPolynomial (Nat.succ_pos s) (s + 1 : ℝ) 0

/-- The stability polynomial of the `n + 2`-stage second-order method is the weighted sum of
`1` and `(1 + X / (n + 1))^(n + 2)`. -/
theorem secondOrderEulerSubsteps_stabilityPolynomial (n : ℕ) :
    (secondOrderEulerSubsteps n).stages (fun p ↦ X * p) 1 1 (n + 2) =
      C (1 / (n + 2 : ℝ)) +
        C (1 - 1 / (n + 2 : ℝ)) * (1 + C (1 / (n + 1 : ℝ)) * X) ^ (n + 2) :=
  eulerWithFinalAverage_stabilityPolynomial (by omega) _ _

private theorem eulerWithFinalAverage_coeff {s : ℕ} (hs : 0 < s) (r a : ℝ) (q : ℕ) :
    ((eulerWithFinalAverage s r a).stages (fun p ↦ X * p) 1 1 s).coeff q =
      (if q = 0 then a else 0) + (1 - a) * ((s.choose q : ℝ) * (1 / r) ^ q) := by
  have hpow : ((1 + C (1 / r) * X) ^ s).coeff q = (s.choose q : ℝ) * (1 / r) ^ q := by
    rw [add_comm, add_pow, finsetSum_coeff]
    simp only [one_pow, mul_one, mul_pow, ← C_pow, mul_right_comm _ (X ^ _),
      ← C_eq_natCast, ← C_mul, coeff_C_mul_X_pow, Finset.sum_ite_eq]
    split_ifs with h
    · simp [mul_comm]
    · rw [Finset.mem_range] at h
      simp [Nat.choose_eq_zero_of_lt (by omega : s < q)]
  rw [eulerWithFinalAverage_stabilityPolynomial hs, coeff_add, coeff_C_mul, coeff_C, hpow]

/-- The stability polynomial of the `s`-fold Euler method agrees with the exponential series
through degree one whenever there is at least one substep. -/
theorem eulerSubsteps_coeff {s q : ℕ} (hs : 0 < s) (hq : q ≤ 1) :
    ((eulerSubsteps s).stages (fun p ↦ X * p) 1 1 s).coeff q = 1 / (q.factorial : ℝ) := by
  rw [eulerSubsteps, eulerWithFinalAverage_coeff hs]
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  interval_cases q <;> simp [hs']

/-- The stability polynomial of the `n + 2`-stage second-order method agrees with the exponential
series through degree two. -/
theorem secondOrderEulerSubsteps_coeff (n : ℕ) {q : ℕ} (hq : q ≤ 2) :
    ((secondOrderEulerSubsteps n).stages (fun p ↦ X * p) 1 1 (n + 2)).coeff q =
      1 / (q.factorial : ℝ) := by
  rw [secondOrderEulerSubsteps, eulerWithFinalAverage_coeff (by omega)]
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
