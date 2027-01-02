/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Mean parallel volumes of balls with random radii

Let `E` be a real normed space of finite dimension `d` with an additive Haar measure `m`, and let
`f` be a real function on a measure space `(α, Q)`, read as a random radius. This file compares the
mean volumes of the closed balls `closedBall 0 (f a)` and of their Minkowski sums with a fixed set
`C` with the moment `∫ (max (f a) 0) ^ d dQ`.

The finiteness of `∫ m (K + C) dQ` for every compact `C` is the standing assumption on the grains
`K` of a Boolean model in stochastic geometry. For balls as grains it says exactly that the radius
has a finite moment of order `d`.

## Main results

* `MeasureTheory.Measure.lintegral_addHaar_closedBall`: the mean volume of the balls is the volume
  of the unit ball times the moment of order `d` of the radius.
* `MeasureTheory.Measure.lintegral_addHaar_closedBall_add_lt_top_iff`: for a finite measure `Q` and
  a nonempty bounded set `C`, the mean volume of `closedBall 0 (f a) + C` is finite if and only if
  the moment of order `d` of the radius is finite.

## References

* G. Last and M. Penrose, *Lectures on the Poisson Process*, Cambridge University Press, 2018,
  Section 17.1, for the assumption on the grains of a Boolean model.
-/

public section

open Bornology Metric Module Set

open scoped ENNReal Pointwise

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
  {α : Type*} [MeasurableSpace α] {Q : Measure α} {f : α → ℝ} {C : Set E}

/-- **Mean volume of a random ball.** For a random radius that is almost everywhere nonnegative,
the mean volume of `closedBall 0 (f a)` is the volume of the unit ball times the moment of order `d`
of the radius, where `d` is the dimension. -/
theorem lintegral_addHaar_closedBall (hf : 0 ≤ᵐ[Q] f) :
    ∫⁻ a, m (closedBall 0 (f a)) ∂Q =
      m (ball 0 1) * ∫⁻ a, ENNReal.ofReal (f a) ^ finrank ℝ E ∂Q := by
  rw [← lintegral_const_mul' _ _ measure_ball_lt_top.ne]
  apply lintegral_congr_ae
  filter_upwards [hf] with a ha
  rw [addHaar_closedBall m 0 ha, ENNReal.ofReal_pow ha, mul_comm]

/-- For a finite measure `Q`, if the radius has a finite moment of order `d`, where `d` is the
dimension, then the mean volume of `closedBall 0 (f a) + C` is finite for every bounded set `C`. -/
theorem lintegral_addHaar_closedBall_add_lt_top [IsFiniteMeasure Q] (hC : IsBounded C)
    (hf : ∫⁻ a, ENNReal.ofReal (f a) ^ finrank ℝ E ∂Q < ∞) :
    ∫⁻ a, m (closedBall 0 (f a) + C) ∂Q < ∞ := by
  obtain ⟨s, hs, hCs⟩ := hC.subset_closedBall_lt 0 0
  set b : ℝ≥0∞ := 2 ^ (max (finrank ℝ E : ℝ) 1 - 1) * m (ball 0 1)
  have hb : b ≠ ∞ := ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
  have hle (a : α) : m (closedBall 0 (f a) + C) ≤
      b * (ENNReal.ofReal (f a) ^ finrank ℝ E + ENNReal.ofReal s ^ finrank ℝ E) := by
    rcases lt_or_ge (f a) 0 with ha | ha
    · simp [closedBall_eq_empty.2 ha]
    calc m (closedBall 0 (f a) + C) ≤ m (closedBall 0 (f a + s)) :=
          measure_mono ((add_subset_add_left hCs).trans_eq
            (by rw [closedBall_add_closedBall ha hs.le, add_zero]))
      _ = (ENNReal.ofReal (f a) + ENNReal.ofReal s) ^ finrank ℝ E * m (ball 0 1) := by
          rw [addHaar_closedBall m 0 (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_add ha hs.le]
      _ ≤ 2 ^ (max (finrank ℝ E : ℝ) 1 - 1) * (ENNReal.ofReal (f a) ^ finrank ℝ E +
            ENNReal.ofReal s ^ finrank ℝ E) * m (ball 0 1) := by
          gcongr
          simpa only [ENNReal.rpow_natCast] using
            ENNReal.rpow_add_le_two_rpow_max_sub_one_mul_rpow_add_rpow (ENNReal.ofReal (f a))
              (ENNReal.ofReal s) (Nat.cast_nonneg (finrank ℝ E))
      _ = _ := by ring
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ hb, lintegral_add_right _ measurable_const, lintegral_const]
  exact ENNReal.mul_lt_top hb.lt_top (ENNReal.add_lt_top.2 ⟨hf, ENNReal.mul_lt_top
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) (measure_lt_top Q _)⟩)

/-- **Finiteness of mean parallel volumes of balls.** For a finite measure `Q` and a nonempty
bounded set `C`, the mean volume of `closedBall 0 (f a) + C` is finite if and only if the radius has
a finite moment of order `d`, where `d` is the dimension. -/
theorem lintegral_addHaar_closedBall_add_lt_top_iff [IsFiniteMeasure Q] (hC : IsBounded C)
    (hC₀ : C.Nonempty) :
    ∫⁻ a, m (closedBall 0 (f a) + C) ∂Q < ∞ ↔
      ∫⁻ a, ENNReal.ofReal (f a) ^ finrank ℝ E ∂Q < ∞ := by
  refine ⟨fun h ↦ ?_, lintegral_addHaar_closedBall_add_lt_top m hC⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [finrank_zero_of_subsingleton]
  obtain ⟨c, hc⟩ := hC₀
  have hle (a : α) : m (ball 0 1) * ENNReal.ofReal (f a) ^ finrank ℝ E ≤
      m (closedBall 0 (f a) + C) := by
    rcases lt_or_ge (f a) 0 with ha | ha
    · simp [ENNReal.ofReal_of_nonpos ha.le, finrank_pos.ne']
    rw [mul_comm, ← ENNReal.ofReal_pow ha, ← addHaar_closedBall m (0 + c) ha,
      ← closedBall_add_singleton]
    exact measure_mono (add_subset_add_left (singleton_subset_iff.2 hc))
  have h' := (lintegral_mono hle).trans_lt h
  rw [lintegral_const_mul' _ _ measure_ball_lt_top.ne] at h'
  exact ENNReal.lt_top_of_mul_ne_top_right h'.ne (measure_ball_pos m 0 one_pos).ne'

end MeasureTheory.Measure
