/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.VolterraCollocation.Superconvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Collocation moments and nodal orders for one and two parameters

The orthogonality integrals `J(ν)` of three sets of collocation parameters, and the order that
`TauCeti.volterraCollocation_nodal_error_le` gives for them on the test equation
`y(t) = 1 - ∫₀ᵗ y(s) ds` on `[0, 1]`, whose solution is `y(t) = e^(-t)`.

* The two Gauss points `1/2 ∓ √3/6` have `J(0) = J(1) = 0` and `J(2) = 1/180`: the iterated
  collocation solution has order `4` at the mesh points.
* The two Radau II points `1/3, 1` have `J(0) = 0`, `J(1) = -1/36` and `J(2) = -1/45`: the
  collocation solution itself has order `3` at the mesh points.
* The midpoint `1/2` has `J(0) = 0` and `J(1) = 1/12`: the iterated collocation solution has order
  `2` at the mesh points.
-/

public section

namespace TauCeti.Examples.VolterraCollocation

open Polynomial Set

/-- The orthogonality integrals of one collocation parameter. -/
theorem collocationMoment_one (a : ℝ) (ν : ℕ) :
    collocationMoment ![a] ν = 1 / (ν + 2) - a / (ν + 1) := by
  have h (s : ℝ) : s ^ ν * ∏ i, (s - ![a] i) = s ^ (ν + 1) - a * s ^ ν := by
    simp only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero, Matrix.cons_val_zero]
    ring
  simp only [collocationMoment_def, h]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  push_cast
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
    zero_pow, sub_zero]
  ring

/-- The orthogonality integrals of two collocation parameters. -/
theorem collocationMoment_two (a b : ℝ) (ν : ℕ) :
    collocationMoment ![a, b] ν = 1 / (ν + 3) - (a + b) / (ν + 2) + a * b / (ν + 1) := by
  have h (s : ℝ) : s ^ ν * ∏ i, (s - ![a, b] i) =
      s ^ (ν + 2) - (a + b) * s ^ (ν + 1) + a * b * s ^ ν := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp only [collocationMoment_def, h]
  rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow, integral_pow]
  push_cast
  simp only [one_pow, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false,
    not_false_eq_true, zero_pow, sub_zero]
  ring

/-- The two Gauss points on `[0, 1]`. -/
noncomputable def gauss : Fin 2 → ℝ := ![1 / 2 - √3 / 6, 1 / 2 + √3 / 6]

/-- The two Radau II points on `[0, 1]`. -/
noncomputable def radau : Fin 2 → ℝ := ![1 / 3, 1]

/-- The midpoint of `[0, 1]`. -/
noncomputable def midpoint : Fin 1 → ℝ := ![1 / 2]

/-- For the two Gauss points `J(0), J(1), J(2) = 0, 0, 1/180`. -/
theorem collocationMoment_gauss : collocationMoment gauss 0 = 0 ∧ collocationMoment gauss 1 = 0 ∧
    collocationMoment gauss 2 = 1 / 180 := by
  have h : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> rw [gauss, collocationMoment_two] <;> push_cast
  · linear_combination (-1 / 36 : ℝ) * h
  · linear_combination (-1 / 72 : ℝ) * h
  · linear_combination (-1 / 108 : ℝ) * h

/-- For the two Radau II points `J(0), J(1), J(2) = 0, -1/36, -1/45`. -/
theorem collocationMoment_radau : collocationMoment radau 0 = 0 ∧
    collocationMoment radau 1 = -1 / 36 ∧ collocationMoment radau 2 = -1 / 45 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [radau, collocationMoment_two] <;> norm_num

/-- For the midpoint `J(0), J(1) = 0, 1/12`. -/
theorem collocationMoment_midpoint : collocationMoment midpoint 0 = 0 ∧
    collocationMoment midpoint 1 = 1 / 12 := by
  refine ⟨?_, ?_⟩ <;> rw [midpoint, collocationMoment_one] <;> norm_num

/-- `e^(-t)` solves the test equation `y(t) = 1 - ∫₀ᵗ y(s) ds`. -/
theorem exp_neg_eq (t : ℝ) :
    Real.exp (-t) = 1 + ∫ s in (0 : ℝ)..t, (-1 : ℝ) * Real.exp (-s) := by
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_neg (fun s ↦ Real.exp s), integral_exp]
  simp

/-- With the two Gauss points, the iterated collocation solution of the test equation has order `4`
at the mesh points. -/
example : ∃ hbar > 0, ∃ C : ℝ, ∀ (N : ℕ) (t : Fin (N + 1) → ℝ) (h : ℝ), IsVolterraMesh 1 h t →
    h < hbar → ∀ p : Fin N → ℝ[X],
      IsVolterraCollocation t gauss (fun _ _ ↦ -1) (fun _ ↦ 1) p →
      ∀ n : Fin N, |Real.exp (-t n.succ) - (1 + ∑ k ∈ Finset.univ.filter (· ≤ n),
        ∫ s in t k.castSucc..t k.succ, (-1) * (p k).eval s)| ≤ C * h ^ 4 := by
  have h3 : 0 < √3 := by positivity
  have h3' : √3 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  obtain ⟨hbar, h0, C, hC⟩ := volterraCollocation_nodal_error_le (T := 1) (c := gauss) (κ := 2)
    (K := fun _ _ ↦ -1) (g := fun _ ↦ 1) (y := fun t ↦ Real.exp (-t))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | (simp [gauss] at hij; linarith))
    (fun j ↦ by fin_cases j <;> simp [gauss] <;> constructor <;> linarith)
    (fun ν hν ↦ by
      interval_cases ν
      exacts [collocationMoment_gauss.1, collocationMoment_gauss.2.1])
    contDiffOn_const contDiffOn_const (by fun_prop) fun t _ ↦ exp_neg_eq t
  exact ⟨hbar, h0, C, fun N t h ht hh p hp ↦ (hC N t h ht hh p hp).1⟩

/-- With the two Radau II points, the collocation solution of the test equation has order `3` at the
mesh points. -/
example : ∃ hbar > 0, ∃ C : ℝ, ∀ (N : ℕ) (t : Fin (N + 1) → ℝ) (h : ℝ), IsVolterraMesh 1 h t →
    h < hbar → ∀ p : Fin N → ℝ[X],
      IsVolterraCollocation t radau (fun _ _ ↦ -1) (fun _ ↦ 1) p →
      ∀ n : Fin N, |Real.exp (-t n.succ) - (p n).eval (t n.succ)| ≤ C * h ^ 3 := by
  obtain ⟨hbar, h0, C, hC⟩ := volterraCollocation_nodal_error_le (T := 1) (c := radau) (κ := 1)
    (K := fun _ _ ↦ -1) (g := fun _ ↦ 1) (y := fun t ↦ Real.exp (-t))
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num [radau] at hij)
    (fun j ↦ by fin_cases j <;> norm_num [radau])
    (fun ν hν ↦ by
      interval_cases ν
      exact collocationMoment_radau.1)
    contDiffOn_const contDiffOn_const (by fun_prop) fun t _ ↦ exp_neg_eq t
  exact ⟨hbar, h0, C, fun N t h ht hh p hp ↦ (hC N t h ht hh p hp).2 ⟨1, by simp [radau]⟩⟩

/-- With the midpoint, the iterated collocation solution of the test equation has order `2` at the
mesh points. -/
example : ∃ hbar > 0, ∃ C : ℝ, ∀ (N : ℕ) (t : Fin (N + 1) → ℝ) (h : ℝ), IsVolterraMesh 1 h t →
    h < hbar → ∀ p : Fin N → ℝ[X],
      IsVolterraCollocation t midpoint (fun _ _ ↦ -1) (fun _ ↦ 1) p →
      ∀ n : Fin N, |Real.exp (-t n.succ) - (1 + ∑ k ∈ Finset.univ.filter (· ≤ n),
        ∫ s in t k.castSucc..t k.succ, (-1) * (p k).eval s)| ≤ C * h ^ 2 := by
  obtain ⟨hbar, h0, C, hC⟩ := volterraCollocation_nodal_error_le (T := 1) (c := midpoint) (κ := 1)
    (K := fun _ _ ↦ -1) (g := fun _ ↦ 1) (y := fun t ↦ Real.exp (-t))
    (Function.injective_of_subsingleton _) (fun j ↦ by fin_cases j; norm_num [midpoint])
    (fun ν hν ↦ by
      interval_cases ν
      exact collocationMoment_midpoint.1)
    contDiffOn_const contDiffOn_const (by fun_prop) fun t _ ↦ exp_neg_eq t
  exact ⟨hbar, h0, C, fun N t h ht hh p hp ↦ (hC N t h ht hh p hp).1⟩

end TauCeti.Examples.VolterraCollocation
