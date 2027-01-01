/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod.SectionMass

/-!
# The product measure of the balls containing a point

Let `E` be a real normed space of finite dimension `d` with an additive Haar measure `m`, and let
`ν` be an s-finite measure on `ℝ`. Read a pair `(c, ρ)` in `E × ℝ` as the ball `ball c ρ`. This file
computes the mass, under `m.prod ν`, of the balls that contain a given point within a given fraction
of their radius: by scaling it is a moment of order `d` of `ν`.

## Main results

* `MeasureTheory.Measure.prod_apply_setOf_mem_and_dist_lt_mul_eq_lintegral`: the balls of radius
  `ρ ∈ s` whose centre has distance less than `ρ * t` from `x` have mass `∫_s m(B(0, ρ t)) ν(dρ)`.
* `MeasureTheory.Measure.prod_apply_setOf_mem_and_dist_lt_mul`: the balls of radius `ρ ∈ s` whose
  centre has distance less than `ρ * t` from `x` have mass
  `m(B(0, t)) ∫_{s ∩ (0, ∞)} ρ ^ d ν(dρ)`.
* `MeasureTheory.Measure.prod_apply_setOf_mem_and_dist_lt_mul_of_nontrivial`: in positive
  dimension the same formula uses the integral over `s` with `ρ` replaced by its positive part.
-/

public section

open Metric Module Set

open scoped ENNReal

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The balls of radius `ρ ∈ s` whose centre has distance less than `ρ * t` from `x` have mass
`∫_s m(B(0, ρ t)) ν(dρ)`. The set `s` need not be measurable, and `t` may be negative. -/
theorem prod_apply_setOf_mem_and_dist_lt_mul_eq_lintegral (m : Measure E) [m.IsAddHaarMeasure]
    (ν : Measure ℝ) [SFinite ν] (s : Set ℝ) (x : E) (t : ℝ) :
    m.prod ν {p | p.2 ∈ s ∧ dist x p.1 < p.2 * t} = ∫⁻ ρ in s, m (ball 0 (ρ * t)) ∂ν := by
  have h := prod_apply_setOf_mem_and_mem (μ := m) (ν := ν) s (t := fun ρ ↦ ball x (ρ * t))
    (measurableSet_lt (measurable_fst.dist measurable_const) (measurable_snd.mul_const t))
  simpa only [mem_ball', addHaar_ball_center m x] using h

/-- **The balls containing a point well inside.** The balls of radius `ρ ∈ s` whose centre has
distance less than `ρ * t` from `x` have mass `m(B(0, t)) ∫_{s ∩ (0, ∞)} ρ ^ d ν(dρ)`, where `d` is
the dimension. For `d ≥ 1` the integral is that over `s`. The set `s` need not be measurable. -/
theorem prod_apply_setOf_mem_and_dist_lt_mul (m : Measure E) [m.IsAddHaarMeasure] (ν : Measure ℝ)
    [SFinite ν] (s : Set ℝ) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    m.prod ν {p | p.2 ∈ s ∧ dist x p.1 < p.2 * t} =
      m (ball 0 t) * ∫⁻ ρ in s ∩ Ioi 0, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν := by
  rw [prod_apply_setOf_mem_and_dist_lt_mul_eq_lintegral,
    ← lintegral_const_mul' _ _ measure_ball_lt_top.ne, inter_comm,
    ← restrict_restrict measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  congr 1 with ρ
  by_cases hρ : 0 < ρ
  · rw [indicator_of_mem (mem_Ioi.2 hρ), addHaar_ball_mul_of_pos m 0 hρ, ENNReal.ofReal_pow hρ.le,
      mul_comm]
  · rw [indicator_of_notMem (by simpa using hρ),
      ball_eq_empty.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hρ) ht), measure_empty]

/-- In positive dimension, for `t ≥ 0`, the balls of radius `ρ ∈ s` whose centre has distance less
than `ρ * t` from `x` have mass `m(B(0, t)) ∫_s (max ρ 0) ^ d ν(dρ)`, where `d` is the dimension.
The set `s` need not be measurable. -/
theorem prod_apply_setOf_mem_and_dist_lt_mul_of_nontrivial [Nontrivial E]
    (m : Measure E) [m.IsAddHaarMeasure] (ν : Measure ℝ) [SFinite ν] (s : Set ℝ) (x : E)
    {t : ℝ} (ht : 0 ≤ t) :
    m.prod ν {p | p.2 ∈ s ∧ dist x p.1 < p.2 * t} =
      m (ball 0 t) * ∫⁻ ρ in s, ENNReal.ofReal ρ ^ finrank ℝ E ∂ν := by
  rw [prod_apply_setOf_mem_and_dist_lt_mul m ν s x ht, inter_comm,
    ← restrict_restrict measurableSet_Ioi, setLIntegral_eq_of_support_subset]
  intro ρ hρ
  by_contra h0
  simp [ENNReal.ofReal_of_nonpos (not_lt.1 h0), finrank_pos.ne'] at hρ

end MeasureTheory.Measure
