/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Measure.Hausdorff.Capacity
import TauCeti.MeasureTheory.Measure.RieszCapacity.Interval
import TauCeti.Topology.MetricSpace.IteratedFunctionSystem.CantorSet

/-!
# Riesz capacity of points, intervals and the Cantor set

* Lebesgue measure on `[0, 1]` is a probability measure of `1/2`-energy `8/3`, so
  `capacity (1/2) [0, 1] ≥ 3/8`.
* The empty set has capacity `0` for every exponent, while a nonempty set has `0`-capacity `1`; for
  `s > 0` every finite set has capacity `0`.
* A nondegenerate compact interval of the line, like every set of reals with nonempty interior,
  has nonzero `s`-capacity exactly when `s < 1`: this is
  `TauCeti.capacity_ne_zero_iff_of_nonempty_interior` in dimension `1`. A point has nonzero
  `s`-capacity exactly when `s ≤ 0`. In the capacitary description of dimension,
  `dimH K = ⨆ {s | capacity s K ≠ 0}, s`, the supremum is therefore `1` for `[0, 1]`, and it is
  not attained, and `0` for a point and for the empty set.
* The middle-thirds Cantor set, of dimension `log 2 / log 3`, has nonzero `s`-capacity for every
  `s < log 2 / log 3` and capacity `0` for every larger `s`.
-/

open MeasureTheory Set TauCeti
open scoped ENNReal

/-- Lebesgue measure on `[0, 1]` has `1/2`-energy `8/3`, so the `1/2`-capacity of `[0, 1]` is at
least `3/8`. -/
example : 3 / 8 ≤ capacity (1 / 2) (Icc (0 : ℝ) 1) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have h := inv_energy_le_capacity (s := 1 / 2) (A := Icc (0 : ℝ) 1)
    (volume.restrict (Icc (0 : ℝ) 1)) (by simp [Measure.restrict_apply' measurableSet_Icc])
  have he : energy (1 / 2) (volume.restrict (Icc (0 : ℝ) 1)) = 8 / 3 := by
    rw [energy_volume_restrict_Icc (by norm_num) zero_le_one]
    norm_num [ENNReal.ofReal_div_of_pos]
  rwa [he, ENNReal.inv_div (by simp) (by simp)] at h

/-- The empty set has capacity `0` for every exponent, including `s = 0`, where a nonempty set has
capacity `1`. -/
example (s : ℝ) : capacity s (∅ : Set ℝ) = 0 ∧ capacity 0 ({0} : Set ℝ) = 1 :=
  ⟨capacity_empty, capacity_zero_left (singleton_nonempty 0)⟩

/-- For `s > 0` a finite set has capacity `0`: every probability measure on it has an atom, at
which the kernel is infinite. -/
example {s : ℝ} (hs : 0 < s) {A : Set ℝ} (hA : A.Finite) : capacity s A = 0 :=
  capacity_eq_zero_of_countable hs hA.countable

/-- No exponent gives the empty set nonzero capacity, so the supremum in the capacitary
description of dimension is `0 = dimH ∅`. -/
example : ⨆ (s : ℝ) (_ : capacity s (∅ : Set ℝ) ≠ 0), ENNReal.ofReal s = 0 := by
  simp

/-- A point has nonzero `s`-capacity exactly when `s ≤ 0`. -/
example {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X] (x : X) (s : ℝ) :
    capacity s {x} ≠ 0 ↔ s ≤ 0 := by
  refine ⟨fun h => ?_, fun hs => capacity_ne_zero_of_nonpos hs (singleton_nonempty x)⟩
  simpa using le_dimH_of_capacity_ne_zero h

/-- The exponents of nonzero capacity of a point are the `s ≤ 0`, so the supremum in the
capacitary description of dimension is `0`. -/
example (x : ℝ) : ⨆ (s : ℝ) (_ : capacity s ({x} : Set ℝ) ≠ 0), ENNReal.ofReal s = 0 := by
  refine le_antisymm (iSup₂_le fun s hs => ?_) bot_le
  exact (ENNReal.ofReal_of_nonpos (by simpa using le_dimH_of_capacity_ne_zero hs)).le

/-- In the capacitary description of the dimension of `[0, 1]` the supremum is `1`, and it is not
attained: the interval has `1`-capacity `0`. -/
example : ⨆ (s : ℝ) (_ : capacity s (Icc (0 : ℝ) 1) ≠ 0), ENNReal.ofReal s = 1 ∧
    capacity 1 (Icc (0 : ℝ) 1) = 0 := by
  refine ⟨?_, not_not.1 fun h => by
    simpa using (capacity_ne_zero_iff_of_nonempty_interior (A := Icc (0 : ℝ) 1) (by simp)).1 h⟩
  rw [← dimH_eq_iSup_capacity isCompact_Icc, Real.dimH_of_nonempty_interior (by simp)]
  simp

/-- The Cantor set has nonzero `s`-capacity for every `s < log 2 / log 3`. -/
example {s : ℝ} (hs : s < Real.log 2 / Real.log 3) : capacity s cantorSet ≠ 0 := by
  refine capacity_ne_zero_of_lt_dimH isCompact_cantorSet ?_
  rw [dimH_cantorSet]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hs

/-- The Cantor set has `s`-capacity `0` for every `s > log 2 / log 3`. -/
example {s : ℝ} (hs : Real.log 2 / Real.log 3 < s) : capacity s cantorSet = 0 := by
  by_contra h
  have := le_dimH_of_capacity_ne_zero h
  rw [dimH_cantorSet, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  exact this.not_gt hs
