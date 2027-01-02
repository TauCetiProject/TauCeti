/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Group.RegularScale
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Regular scales of the balls of a normed space

The closed balls about `0` in a real normed space of finite dimension `d` form an increasing family
with `closedBall 0 s + closedBall 0 t ⊆ closedBall 0 (s + t)`, and halving the radius divides their
Haar measure by `2 ^ d ≤ 25 ^ d`. So the general results on regular scales apply to them: some
radius in `[1 / 2, 1]` is regular with constant `200 * max 1 d`, and the ball of that radius is
almost invariant under short translations.
-/

public section

open MeasureTheory Measure Metric Module Set
open scoped Pointwise symmDiff

namespace TauCeti.Examples.RegularScale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Some radius in `[1 / 2, 1]` is regular for the measure of closed balls about `0`. -/
example : ∃ ρ ∈ Icc (1 / 2 : ℝ) 1, IsRegularScale (fun t ↦ μ.real (closedBall (0 : E) t))
    (200 * max 1 (finrank ℝ E : ℝ)) ρ := by
  refine MonotoneOn.exists_isRegularScale_measureReal
    (fun _ _ _ _ hst ↦ closedBall_subset_closedBall hst) zero_le_one
    measure_closedBall_lt_top.ne ?_
  have hball : μ.real (closedBall (0 : E) (1 / 2)) =
      (1 / 2) ^ finrank ℝ E * μ.real (closedBall (0 : E) 1) := by
    simp only [measureReal_def]
    rw [addHaar_closedBall' μ 0 (by norm_num), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  rw [hball, ← mul_assoc, ← mul_pow]
  exact le_mul_of_one_le_left measureReal_nonneg (one_le_pow₀ (by norm_num))

/-- At a regular radius `ρ`, translating by a vector of norm at most `κ * ρ` moves only a small
proportion of the ball. -/
example {K κ ρ : ℝ} (h : IsRegularScale (fun t ↦ μ.real (closedBall (0 : E) t)) K ρ) (hK : 1 ≤ K)
    (hρ : 0 ≤ ρ) (hκ : 0 ≤ κ) (hKκ : K * κ ≤ 1) {y : E} (hy : ‖y‖ ≤ κ * ρ) :
    μ.real (closedBall (0 : E) ρ ∆ (y +ᵥ closedBall (0 : E) ρ)) ≤
      2 * (K * κ) * μ.real (closedBall (0 : E) ρ) :=
  h.measureReal_symmDiff_vadd_le (fun _ _ _ _ hst ↦ closedBall_subset_closedBall hst)
    (fun s t hs ht ↦ by rw [closedBall_add_closedBall hs ht, add_zero])
    measurableSet_closedBall.nullMeasurableSet measurableSet_closedBall.nullMeasurableSet
    measure_closedBall_lt_top.ne hK hρ hκ hKκ (by simpa using hy) (by simpa using hy)

end TauCeti.Examples.RegularScale
