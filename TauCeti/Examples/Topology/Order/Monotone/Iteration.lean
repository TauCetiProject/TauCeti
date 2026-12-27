/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat
import TauCeti.Topology.Order.Monotone.Iteration

/-!
# Regression examples: monotone iteration

These examples check the theorems of monotone iteration,
`MonotoneOn.exists_isLeast_fixedPoints_tendsto_iterate` and
`MonotoneOn.exists_isGreatest_fixedPoints_tendsto_iterate`, from a downstream module:

* on `ℝ`, the square root is monotone and continuous on `[1/4, 4]`, with `1/4 ≤ √(1/4)` and
  `√4 ≤ 4`; its only fixed point there is `1`, so the iterates of `√` from `1/4` and from `4` both
  tend to `1`;
* the compactness hypothesis cannot be dropped: on `ℚ`, the map `x ↦ x + (2 - x²)/4` is monotone
  and continuous on `[1, 2]`, sends `1` to `5/4` and `2` to `3/2`, and has no fixed point in
  `[1, 2]`, since a fixed point would be a rational square root of `2`.
-/

open Filter Function Set Topology

-- The iterates of `√` from `1/4` increase to `1`, and those from `4` decrease to `1`.
example : Tendsto (fun k ↦ Real.sqrt^[k] (1 / 4)) atTop (𝓝 1) ∧
    Tendsto (fun k ↦ Real.sqrt^[k] 4) atTop (𝓝 1) := by
  -- The only fixed point of `√` in `[1/4, 4]` is `1`.
  have hfix {x : ℝ} (hx : x ∈ Icc (1 / 4 : ℝ) 4 ∩ fixedPoints Real.sqrt) : x = 1 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ x by linarith [hx.1.1])
    rw [hx.2.eq] at hsq
    nlinarith [hx.1.1]
  -- `√` maps `[1/4, 4]` into `[1/2, 2]`.
  have hmaps : MapsTo Real.sqrt (Icc (1 / 4 : ℝ) 4) (Icc (1 / 4) 4) := by
    intro x hx
    have h₁ : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h₂ : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hlo := Real.sqrt_le_sqrt hx.1
    have hhi := Real.sqrt_le_sqrt hx.2
    rw [h₁] at hlo
    rw [h₂] at hhi
    exact ⟨by linarith, by linarith⟩
  have hmono : MonotoneOn Real.sqrt (Icc (1 / 4 : ℝ) 4) := fun _ _ _ _ h ↦ Real.sqrt_le_sqrt h
  have ha := (hmaps ⟨le_rfl, by norm_num⟩).1
  have hb := (hmaps ⟨by norm_num, le_rfl⟩).2
  obtain ⟨lo, hlo, hlim₁⟩ := hmono.exists_isLeast_fixedPoints_tendsto_iterate (by norm_num)
    Real.continuous_sqrt.continuousOn ha hb isCompact_Icc hmaps
  obtain ⟨hi, hhi, hlim₂⟩ := hmono.exists_isGreatest_fixedPoints_tendsto_iterate (by norm_num)
    Real.continuous_sqrt.continuousOn ha hb isCompact_Icc hmaps
  rw [hfix hlo.1] at hlim₁
  rw [hfix hhi.1] at hlim₂
  exact ⟨hlim₁, hlim₂⟩

-- Without compactness, monotone iteration fails: on `ℚ`, the map `x ↦ x + (2 - x²)/4` satisfies
-- every other hypothesis on `[1, 2]` and has no fixed point there.
example :
    MonotoneOn (fun x : ℚ ↦ x + (2 - x ^ 2) / 4) (Icc 1 2) ∧
      Continuous (fun x : ℚ ↦ x + (2 - x ^ 2) / 4) ∧
      (1 : ℚ) ≤ 1 + (2 - 1 ^ 2) / 4 ∧ (2 : ℚ) + (2 - 2 ^ 2) / 4 ≤ 2 ∧
      Icc (1 : ℚ) 2 ∩ fixedPoints (fun x : ℚ ↦ x + (2 - x ^ 2) / 4) = ∅ := by
  refine ⟨fun x hx y hy hxy ↦ ?_, by fun_prop, by norm_num, by norm_num, ?_⟩
  · nlinarith [hx.2, hy.2]
  · refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
    have hx2 : x ^ 2 = 2 := by
      have := (mem_fixedPoints.1 hx.2).eq
      linarith
    have hx0 : (0 : ℝ) ≤ x := by exact_mod_cast (zero_le_one.trans hx.1.1)
    refine irrational_sqrt_two ⟨x, ?_⟩
    rw [← Real.sqrt_sq hx0, ← Rat.cast_pow, hx2, Rat.cast_ofNat]
