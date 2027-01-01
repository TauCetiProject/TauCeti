/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Squared radial coordinate of an oblate spheroid

The larger quadratic root gives the square of the polar semiaxis. The formula
allows signed focal parameters and degenerates to the Euclidean norm squared at zero.
-/

public section

noncomputable section

open Real

namespace TauCeti

/-- Squared polar semiaxis of the confocal oblate spheroid through a point. -/
def oblateRadiusSq (a : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let b := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2
  (b + √(b ^ 2 + 4 * (a * x 2) ^ 2)) / 2

variable {a : ℝ} {x : EuclideanSpace ℝ (Fin 3)}

/-- Explicit larger root of the oblate radial quadratic. -/
theorem oblateRadiusSq_def :
    oblateRadiusSq a x =
      let b := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2
      (b + √(b ^ 2 + 4 * (a * x 2) ^ 2)) / 2 := (rfl)

/-- The positive locus is the complement of the focal disk, including for zero spin. -/
theorem oblateRadiusSq_pos_iff :
    0 < oblateRadiusSq a x ↔ x 2 ≠ 0 ∨ a ^ 2 < x 0 ^ 2 + x 1 ^ 2 := by
  unfold oblateRadiusSq
  dsimp only
  rw [div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 2),
    ← neg_lt_iff_pos_add', ← not_le, Real.sqrt_le_iff, neg_sq]
  by_cases hz : x 2 = 0
  · simp [hz]
  refine iff_of_true ?_ (.inl hz)
  by_cases ha : a = 0
  · intro h
    have hle := h.1
    rw [ha, zero_pow (by decide : 2 ≠ 0)] at hle
    linarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_pos_of_ne_zero hz]
  · have h : 0 < (a * x 2) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha hz)
    exact fun h' ↦ (not_lt_of_ge h'.2) (lt_add_of_pos_right _ (mul_pos (by norm_num) h))

/-- The quadratic identity holds even on the focal disk. -/
theorem oblateRadiusSq_mul_sub :
    oblateRadiusSq a x * (oblateRadiusSq a x - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2)) =
      a ^ 2 * x 2 ^ 2 := by
  rw [oblateRadiusSq_def]
  dsimp only
  set b := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - a ^ 2
  have h := Real.sq_sqrt (show 0 ≤ b ^ 2 + 4 * (a * x 2) ^ 2 by positivity)
  linarith

end TauCeti
