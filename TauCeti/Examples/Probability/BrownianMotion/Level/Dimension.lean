/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import TauCeti.Topology.MetricSpace.BoxCountingDimension
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.BrownianMotion.Level.Dimension
import TauCeti.Probability.BrownianMotion.Level.Hit
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Examples for the dimension of the level sets of Brownian motion

A level set of a real Brownian motion has Hausdorff dimension at most `1 / 2`, but infinite
box-counting dimensions, so for whole level sets the two notions of dimension differ. The dimension
`1 / 2` reflects the count of the intervals that meet the level set: on average at most `96` of the
`1024` dyadic intervals of `[0, 1]` of length `2⁻¹⁰` do.

A level `c > 0` is avoided up to time `T` with probability `1 - 2 P(c ≤ B T)`. For `c ≠ 0` this
event has positive probability, and on it the part of the level set up to time `T` is empty, of
box-counting dimension `0`. So `1 / 2` is not an almost sure lower bound there.
-/

public section

open MeasureTheory ProbabilityTheory Set TauCeti
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The Hausdorff dimension of a level set is almost surely smaller than its lower box-counting
dimension. -/
example (hB : IsBrownianReal B P) (c : ℝ) :
    ∀ᵐ ω ∂P, dimH {t | B t ω = c} < lowerBoxDim {t | B t ω = c} := by
  filter_upwards [hB.ae_dimH_levelSet_le c, hB.ae_forall_lowerBoxDim_levelSet_eq_top] with ω h h'
  exact h.trans_lt (by simp [h' c])

/-- On average, at most `96` of the `1024` dyadic intervals of `[0, 1]` of length `2⁻¹⁰` meet the
level set, three times the square root of their number. -/
example (hB : IsBrownianReal B P) (c : ℝ) :
    ∑ k ∈ Finset.range 1024, P {ω | ∃ t ∈ Icc (k * 1024⁻¹ : ℝ≥0) (k * 1024⁻¹ + 1024⁻¹), B t ω = c} ≤
      96 := by
  have h : √(1024 : ℝ) = 32 := by
    rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine (hB.sum_measure_exists_mem_Icc_eq_le c (by positivity) 1024).trans_eq ?_
  norm_num [h]

/-- A level `c > 0` is avoided up to time `T` with probability `1 - 2 P(c ≤ B T)`. -/
example (hB : IsBrownianReal B P) (T : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    P {ω | ∀ t ≤ T, B t ω ≠ c} = 1 - 2 * P {ω | c ≤ B T ω} := by
  have hcompl : {z : ℝ | |z| < c} = {z | c ≤ |z|}ᶜ := by ext; simp
  rw [hB.measure_forall_le_ne_eq, abs_of_pos hc, hcompl,
    prob_compl_eq_one_sub (measurableSet_le measurable_const continuous_abs.measurable),
    Measure.measure_setOf_le_abs _ hc,
    (hB.hasLaw_eval T).measure_eq (p := (c ≤ ·)) measurableSet_Ici, Ici_def]

/-- For `c ≠ 0`, the part of the level set up to time `T` has upper box-counting dimension `0` with
positive probability. -/
example (hB : IsBrownianReal B P) (T : ℝ≥0) {c : ℝ} (hc : c ≠ 0) :
    0 < P {ω | upperBoxDim ({t | B t ω = c} ∩ Iic T) = 0} := by
  refine (hB.measure_forall_le_ne_pos T hc).trans_le (measure_mono fun ω hω ↦ ?_)
  have hempty : {t | B t ω = c} ∩ Iic T = ∅ :=
    eq_empty_of_forall_notMem fun t ht ↦ hω t ht.2 ht.1
  simp [hempty]
