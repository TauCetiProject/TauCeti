/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Algebra.ContinuedFractions.Euclidean
import TauCeti.Dynamics.Rotation.ThreeGap.ContFract

/-!
# The first convergent denominators of π

The digits `a₁ = 7` and `a₂ = 15` give `q₁ = 7` and `q₂ = 15 · 7 + 1 = 106`.
Among the first seven points of the rotation by π, the largest has index `6`. -/

open Real TauCeti.Rotation
open GenContFract (of of_partDens_get?_zero of_partDens_get?_succ)

example : (of π).partDens.get? 0 = some 7 ∧ convDen π 2 = 106 ∧ returnNeg π 7 = 6 := by
  have hf : Int.fract π = π - 3 := by norm_num [Int.fract, floor_pi_eq_three]
  have hp : 0 < Int.fract π := by linarith [pi_gt_three]
  have hlo : 7 + 1 / 16 < (Int.fract π)⁻¹ := by
    rw [← one_div, lt_div_iff₀ hp]; linarith [pi_lt_d20]
  have hhi : (Int.fract π)⁻¹ < 7 + 1 / 15 := by
    rw [inv_lt_iff_one_lt_mul₀ hp]; linarith [pi_gt_d6]
  have ha : ⌊(Int.fract π)⁻¹⌋ = 7 := by
    rw [Int.floor_eq_iff]; constructor <;> norm_num <;> linarith
  have h₁ : (of π).partDens.get? 0 = some 7 := by norm_num [of_partDens_get?_zero hp.ne', ha]
  have hq₁ : convDen π 1 = 7 := convDen_one (by norm_num [h₁])
  have hg : Int.fract (Int.fract π)⁻¹ = (Int.fract π)⁻¹ - 7 := by rw [Int.fract, ha]; norm_num
  have hq : 0 < Int.fract (Int.fract π)⁻¹ := by linarith
  have hb : ⌊(Int.fract (Int.fract π)⁻¹)⁻¹⌋ = 15 := by
    rw [Int.floor_eq_iff, ← one_div, le_div_iff₀ hq, div_lt_iff₀ hq]
    constructor <;> norm_num <;> linarith
  have h₂ : (of π).partDens.get? (0 + 1) = some ((15 : ℕ) : ℝ) := by
    rw [of_partDens_get?_succ, of_partDens_get?_zero hq.ne', hb]; norm_num
  refine ⟨h₁, ?_, returnNeg_eq_sub_one_of_le_convDen_one hq₁.ge⟩
  rw [convDen_add_two h₂, hq₁, convDen_zero]
