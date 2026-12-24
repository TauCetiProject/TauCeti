/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecificLimits.DyadicSum

/-!
# Dyadic square sums of the values of a Schwartz function

* `SchwartzMap.exists_forall_sum_norm_two_zpow_smul_sq_le`: for a Schwartz function `m` with
  `m 0 = 0`, the finite sums of `‖m (2 ^ j ξ)‖ ^ 2` over integers `j` are bounded uniformly in `ξ`
  and in the set of integers.

For `m = 𝓕 ψ` with `∫ ψ = 0`, Plancherel's theorem turns this into the bound of the dyadic square
function `(∑ j, ‖ψ_j ⋆ f‖ ^ 2) ^ (1 / 2)` in `L²`, where `ψ_j x = 2 ^ (j n) ψ (2 ^ j x)`.
-/

public section

open scoped SchwartzMap

namespace SchwartzMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A Schwartz function `m` with `m 0 = 0` is square summable along the dyadic dilates of a point,
uniformly in the point: there is `C` with `∑ j ∈ s, ‖m (2 ^ j ξ)‖ ^ 2 ≤ C` for all `ξ` and all
finite sets `s` of integers. -/
theorem exists_forall_sum_norm_two_zpow_smul_sq_le (m : 𝓢(E, F)) (hm : m 0 = 0) :
    ∃ C : ℝ, ∀ (ξ : E) (s : Finset ℤ), ∑ j ∈ s, ‖m ((2 : ℝ) ^ j • ξ)‖ ^ 2 ≤ C := by
  -- `‖m x‖ ≤ A ‖x‖` and `‖x‖ ‖m x‖ ≤ A`.
  set A := max (SchwartzMap.seminorm ℝ 0 1 m) (SchwartzMap.seminorm ℝ 1 0 m)
  have hA₁ (x : E) : ‖m x‖ ≤ A * ‖x‖ := by
    have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (fun y _ ↦ m.differentiableAt) (fun y _ ↦ m.norm_fderiv_le_seminorm ℝ y)
      (Set.mem_univ 0) (Set.mem_univ x)
    rw [hm, sub_zero, sub_zero] at h
    exact h.trans (by gcongr; exact le_max_left _ _)
  have hA₂ (x : E) : ‖x‖ * ‖m x‖ ≤ A := by
    have h := m.norm_pow_mul_le_seminorm ℝ 1 x
    rw [pow_one] at h
    exact h.trans (le_max_right _ _)
  have hle (ξ : E) (j : ℤ) : ‖m ((2 : ℝ) ^ j • ξ)‖ ^ 2 ≤
      A ^ 2 * min ((4 : ℝ) ^ j * ‖ξ‖ ^ 2) (((4 : ℝ) ^ j * ‖ξ‖ ^ 2) ^ (-1 : ℝ)) := by
    have hx : (4 : ℝ) ^ j * ‖ξ‖ ^ 2 = ‖(2 : ℝ) ^ j • ξ‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, sq ((2 : ℝ) ^ j), ← mul_zpow]
      norm_num
    rw [hx, Real.rpow_neg_one, mul_min_of_nonneg _ _ (sq_nonneg A)]
    generalize (2 : ℝ) ^ j • ξ = x
    refine le_min (by rw [← mul_pow]; gcongr; exact hA₁ x) ?_
    obtain rfl | h0 := eq_or_ne x 0
    · simp [hm]
    · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← mul_pow, mul_comm]
      gcongr
      exact hA₂ x
  refine ⟨A ^ 2 * ((1 - (4 : ℝ)⁻¹)⁻¹ + (1 - (4 : ℝ) ^ (-1 : ℝ))⁻¹), fun ξ s ↦
    (Finset.sum_le_sum fun j _ ↦ hle ξ j).trans ?_⟩
  rw [← Finset.mul_sum]
  gcongr
  exact TauCeti.sum_min_zpow_mul_rpow_neg_le (by norm_num) one_pos _ s

end SchwartzMap
