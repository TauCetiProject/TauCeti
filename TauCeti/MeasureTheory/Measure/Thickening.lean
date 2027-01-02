/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Normed.Order.UpperLower

/-!
# Shells around the superlevel sets of a function

For a function `f` on an extended pseudometric space `X` and a radius `r`, consider the pairs
`(x, t)` of a point and a level such that `x` lies in the shell `{f > t}_r \ {f > t}`, where
`A_r = Metric.thickening r A` is the open `r`-neighborhood of `A`. This file proves that the set of
these pairs is measurable, and bounds the length of the set of levels paired with a given point. By
Tonelli's theorem, these two facts bound the integral over `t` of the mass of the shells by an
integral over `X`.

## Main results

* `Measurable.measurableSet_setOf_mem_thickening_sdiff`: joint measurability of the shells, for a
  measurable function with values in a second-countable linear order.
* `TauCeti.volume_setOf_mem_thickening_sdiff_le`: for any real function, the levels `t` for which
  `x` lies in the shell around `{f > t}` have length at most `r` times the supremum of the
  difference quotients of `f` at `x` at distance less than `r`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

variable {X : Type*} [PseudoEMetricSpace X]

/-- The pairs `(x, t)` such that `x` lies in the shell of radius `r` around `{f > t}` form a
measurable set. -/
-- The prefix `_root_` keeps `edist` from resolving to `Measurable.edist` in the proof.
theorem _root_.Measurable.measurableSet_setOf_mem_thickening_sdiff {α : Type*} [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace α] [LinearOrder α] [OrderClosedTopology α]
    [SecondCountableTopology α] [MeasurableSpace α] [OpensMeasurableSpace α] {f : X → α}
    (hf : Measurable f) (r : ℝ) :
    MeasurableSet {p : X × α | p.1 ∈ thickening r {y | p.2 < f y} \ {y | p.2 < f y}} := by
  have h1 : IsOpen {p : X × α | p.1 ∈ thickening r {y | p.2 < f y}} := by
    have : {p : X × α | p.1 ∈ thickening r {y | p.2 < f y}} =
        ⋃ y, {p : X × α | p.2 < f y ∧ edist p.1 y < ENNReal.ofReal r} := by
      ext p
      simp [mem_thickening_iff_exists_edist_lt]
    rw [this]
    exact isOpen_iUnion fun y ↦ (isOpen_lt continuous_snd continuous_const).inter
      (isOpen_lt (continuous_fst.edist continuous_const) continuous_const)
  exact h1.measurableSet.diff (measurableSet_lt measurable_snd (hf.comp measurable_fst))

/-- The levels `t` for which `x` lies in the shell of radius `r` around `{f > t}` fill a set of
length at most `r` times the supremum of the difference quotients of `f` at `x` at distance less
than `r`. No regularity of `f` is needed: the supremum is infinite if `f y ≠ f x` for some `y` at
distance `0` from `x`. -/
theorem TauCeti.volume_setOf_mem_thickening_sdiff_le (f : X → ℝ) (r : ℝ) (x : X) :
    volume {t : ℝ | x ∈ thickening r {y | t < f y} \ {y | t < f y}} ≤
      (⨆ (y : X) (_ : edist y x < ENNReal.ofReal r), edist (f y) (f x) / edist y x) *
        ENNReal.ofReal r := by
  set L := ⨆ (y : X) (_ : edist y x < ENNReal.ofReal r), edist (f y) (f x) / edist y x
  have key {t t' : ℝ} (ht : x ∈ thickening r {y | t < f y} \ {y | t < f y})
      (ht' : x ∈ thickening r {y | t' < f y} \ {y | t' < f y}) (htt' : t ≤ t') :
      edist t t' ≤ L * ENNReal.ofReal r := by
    obtain ⟨y, hy, hxy⟩ := (mem_thickening_iff_exists_edist_lt _ _).1 ht'.1
    have hxt : f x ≤ t := not_lt.1 ht.2
    have hty : t' < f y := hy
    rw [edist_comm] at hxy
    have hL : edist (f y) (f x) / edist y x ≤ L :=
      le_iSup₂ (f := fun y (_ : edist y x < ENNReal.ofReal r) ↦
        edist (f y) (f x) / edist y x) y hxy
    calc edist t t' ≤ edist (f y) (f x) := by
          simp only [edist_comm (f y), edist_dist]
          exact ENNReal.ofReal_le_ofReal (dist_le_dist_of_le hxt htt' hty.le)
      _ ≤ edist (f y) (f x) / edist y x * ENNReal.ofReal r := by
          rcases eq_or_ne (edist (f y) (f x)) 0 with h0 | h0
          · simp [h0]
          rcases eq_or_ne (edist y x) 0 with h | h
          · rw [h, ENNReal.div_zero h0, ENNReal.top_mul (pos_of_gt hxy).ne']
            exact le_top
          · calc edist (f y) (f x) = edist (f y) (f x) / edist y x * edist y x :=
                  (ENNReal.div_mul_cancel h hxy.ne_top).symm
              _ ≤ _ := by gcongr
      _ ≤ L * ENNReal.ofReal r := by gcongr
  refine (Real.volume_le_diam _).trans (ediam_le fun t ht t' ht' ↦ ?_)
  rcases le_total t t' with h | h
  · exact key ht ht' h
  · rw [edist_comm]
    exact key ht' ht h
