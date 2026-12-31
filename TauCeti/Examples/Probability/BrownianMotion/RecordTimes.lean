/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
import TauCeti.Probability.BrownianMotion.RecordTimes

/-!
# Examples for the record times of Brownian motion

A window `[a, 2a]` with `a ≠ 0` contains a record time with probability `1 / 2`. The hypotheses of
the theorems on record times are needed: time `0` is always a record time, so a window starting at
`0` always contains one, and it is the only record time up to the horizon `T = 0`, where the record
times have dimension `0`. With positive probability the record times in `[1, 2]` have dimension `0`,
so the lower bound `1 / 2` for the record times in `[0, T]` does not extend to later windows.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Brownian motion has a record time in `[a, 2a]` with probability `1 / 2`. -/
example (hB : IsBrownianReal B P) {a : ℝ≥0} (ha : a ≠ 0) :
    P {ω | ∃ t ∈ Icc a (a + a), ∀ s ≤ t, B s ω ≤ B t ω} = ENNReal.ofReal (1 / 2) := by
  rw [hB.measure_exists_mem_Icc_recordTime_eq ha, div_self (NNReal.coe_ne_zero.2 ha), sqrt_one,
    arctan_one]
  congr 1
  field_simp
  norm_num

/-- Every path has a record time in a window starting at time `0`, so the hypothesis `a ≠ 0` cannot
be dropped. -/
example (ε : ℝ≥0) (ω : Ω) : ∃ t ∈ Icc 0 (0 + ε), ∀ s ≤ t, B s ω ≤ B t ω :=
  ⟨0, ⟨le_rfl, zero_le⟩, fun s hs ↦ by rw [nonpos_iff_eq_zero.1 hs]⟩

/-- Up to the horizon `T = 0`, the record times have dimension `0`, so the hypothesis `0 < T` cannot
be dropped from the lower bound `1 / 2`. -/
example (ω : Ω) : dimH {t : ℝ≥0 | t ≤ 0 ∧ ∀ s ≤ t, B s ω ≤ B t ω} = 0 :=
  (subsingleton_singleton.anti fun _ ht ↦ nonpos_iff_eq_zero.1 ht.1 :
    {t : ℝ≥0 | t ≤ 0 ∧ ∀ s ≤ t, B s ω ≤ B t ω}.Subsingleton).dimH_zero

/-- With positive probability, the record times in the window `[1, 2]` have dimension `0`. -/
example (hB : IsBrownianReal B P) :
    0 < P {ω | dimH {t : ℝ≥0 | t ∈ Icc 1 (1 + 1) ∧ ∀ s ≤ t, B s ω ≤ B t ω} = 0} := by
  refine (hB.measure_forall_mem_Icc_exists_lt_pos one_ne_zero 1).trans_le
    (measure_mono fun ω hω ↦ ?_)
  have h : {t : ℝ≥0 | t ∈ Icc 1 (1 + 1) ∧ ∀ s ≤ t, B s ω ≤ B t ω} = ∅ :=
    eq_empty_of_forall_notMem fun t ⟨ht, hrec⟩ ↦
      let ⟨s, hs, hlt⟩ := hω t ht
      hlt.not_ge (hrec s hs)
  rw [mem_ofPred_eq, h, dimH_empty]
