/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pick.CaratheodoryFejer.OrderOne
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Examples.Analysis.Complex.Pick.SchurParameters

/-!
# Examples: Schur functions with a given value and derivative at the origin

A Schur function with `f 0 = a` and `deriv f 0 = b` exists exactly when `‖b‖ ≤ 1 - ‖a‖ ^ 2`, and it
is unique on the disc in the case of equality.

| `a`     | `b`       | solutions                                                     |
|---------|-----------|---------------------------------------------------------------|
| `1 / 2` | `1`       | none, although both coefficients have modulus at most one     |
| `1 / 2` | `1 / 2`   | several, such as `(1 + z) / 2` and `(3 + 4 z) / (6 + 2 z)`    |
| `0`     | `1`       | only `z`                                                      |
| `3 / 5` | `16 / 25` | only `(z + 3 / 5) / (1 + 3 z / 5)`                            |
| `3 / 5` | `13 / 20` | none                                                          |
| `1`     | `0`       | only the constant `1`                                         |
| `1`     | `1 / 10`  | none                                                          |
-/

open Metric Set

namespace TauCeti

-- There is no Schur function with `f 0 = 1 / 2` and `deriv f 0 = 1`.
example : ¬∃ f, IsSchurFunction f ∧ f 0 = 1 / 2 ∧ deriv f 0 = 1 := by
  rw [exists_isSchurFunction_apply_zero_deriv_iff]
  norm_num

-- There is no Schur function with `f 0 = 3 / 5` and `deriv f 0 = 13 / 20`.
example : ¬∃ f, IsSchurFunction f ∧ f 0 = 3 / 5 ∧ deriv f 0 = 13 / 20 := by
  rw [exists_isSchurFunction_apply_zero_deriv_iff]
  norm_num

-- There is no Schur function with `f 0 = 1` and `deriv f 0 = 1 / 10`.
example : ¬∃ f, IsSchurFunction f ∧ f 0 = 1 ∧ deriv f 0 = 1 / 10 := by
  rw [exists_isSchurFunction_apply_zero_deriv_iff]
  norm_num

-- There are several Schur functions with `f 0 = 1 / 2` and `deriv f 0 = 1 / 2`, such as
-- `(1 + z) / 2` and `(3 + 4 z) / (6 + 2 z)`.
example : ¬∀ f g, IsSchurFunction f → IsSchurFunction g → f 0 = 1 / 2 → deriv f 0 = 1 / 2 →
    g 0 = 1 / 2 → deriv g 0 = 1 / 2 → EqOn f g (ball 0 1) := by
  rw [apply_zero_deriv_interpolant_unique_iff]
  norm_num

example : (IsSchurFunction (fun z ↦ (1 + z) / 2) ∧ (1 + 0 : ℂ) / 2 = 1 / 2 ∧
      deriv (fun z : ℂ ↦ (1 + z) / 2) 0 = 1 / 2) ∧
    (IsSchurFunction (fun z ↦ (3 + 4 * z) / (6 + 2 * z)) ∧
      (3 + 4 * 0 : ℂ) / (6 + 2 * 0) = 1 / 2 ∧
      deriv (fun z : ℂ ↦ (3 + 4 * z) / (6 + 2 * z)) 0 = 1 / 2) ∧
    ¬EqOn (fun z : ℂ ↦ (1 + z) / 2) (fun z ↦ (3 + 4 * z) / (6 + 2 * z)) (ball 0 1) := by
  have h : (fun z : ℂ ↦ (3 + 4 * z) / (6 + 2 * z)) = schurUnstep (1 / 2) fun _ ↦ 2 / 3 := by
    ext z
    rw [schurUnstep_apply, ← mul_div_mul_left (1 / 2 + _) _ (by norm_num : (6 : ℂ) ≠ 0)]
    congr 1
    · ring
    · simp only [map_div₀, map_one, map_ofNat]
      ring
  refine ⟨⟨isSchurFunction_one_add_div_two, by norm_num, ?_⟩, ⟨?_, by norm_num, ?_⟩, fun h' ↦ ?_⟩
  · exact (HasDerivAt.div_const ((hasDerivAt_id' (0 : ℂ)).const_add 1) 2).deriv
  · rw [h]
    exact (IsSchurFunction.const (by norm_num)).schurUnstep (by norm_num)
  · rw [h, (hasDerivAt_schurUnstep_zero _ continuousAt_const).deriv]
    norm_num [map_ofNat]
  · have := h' (x := 1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
    norm_num at this

-- The identity is the only Schur function with `f 0 = 0` and `deriv f 0 = 1`.
example {f : ℂ → ℂ} (hf : IsSchurFunction f) (h₀ : f 0 = 0) (h₁ : deriv f 0 = 1) :
    EqOn f (fun z ↦ z) (ball 0 1) :=
  (apply_zero_deriv_interpolant_unique_iff 0 1).mpr (by simp) f _ hf isSchurFunction_id h₀ h₁ rfl
    (deriv_id 0)

-- The constant `1` is the only Schur function with `f 0 = 1` and `deriv f 0 = 0`.
example {f : ℂ → ℂ} (hf : IsSchurFunction f) (h₀ : f 0 = 1) (h₁ : deriv f 0 = 0) :
    EqOn f (fun _ ↦ 1) (ball 0 1) :=
  (apply_zero_deriv_interpolant_unique_iff 1 0).mpr (by simp) f _ hf
    (IsSchurFunction.const norm_one.le) h₀ h₁ rfl (deriv_const 0 1)

-- The disc automorphism `(z + 3 / 5) / (1 + 3 z / 5)` is the only Schur function with
-- `f 0 = 3 / 5` and `deriv f 0 = 16 / 25`.
example {f : ℂ → ℂ} (hf : IsSchurFunction f) (h₀ : f 0 = 3 / 5) (h₁ : deriv f 0 = 16 / 25) :
    EqOn f (fun z ↦ (z + 3 / 5) / (1 + 3 * z / 5)) (ball 0 1) := by
  have h : (fun z : ℂ ↦ (z + 3 / 5) / (1 + 3 * z / 5)) = schurUnstep (3 / 5) fun _ ↦ 1 := by
    ext z
    simp [schurUnstep_apply, map_ofNat, add_comm, mul_div_right_comm]
  rw [h]
  refine (apply_zero_deriv_interpolant_unique_iff (3 / 5) (16 / 25)).mpr (by norm_num) f _ hf
    ((IsSchurFunction.const norm_one.le).schurUnstep (by norm_num)) h₀ h₁ (by simp) ?_
  rw [(hasDerivAt_schurUnstep_zero _ continuousAt_const).deriv]
  norm_num [map_ofNat]

end TauCeti
