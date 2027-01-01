/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Convex.Measure

/-!
# Haar measure of closures of convex sets and of unbounded convex sets

The frontier of a convex set in a finite-dimensional real normed space is null for every additive
Haar measure (`Convex.addHaar_frontier`), and a convex set with interior points has finite measure
only if it is bounded (`MeasureTheory.Measure.isBounded_iff_measure_ne_top_of_convex`). This file
draws two consequences that reduce statements about the measure of convex sets to compact convex
sets: in a Minkowski sum of convex sets a summand may be replaced by its closure, and an unbounded
convex set has measure `0` or `∞`, hence real-valued measure `0`.

## Main results

* `Convex.addHaar_closure_add`: `μ (closure s + t) = μ (s + t)` for convex `s` and `t`.
* `Convex.addHaar_real_eq_zero_of_not_isBounded`: `μ.real s = 0` for unbounded convex `s`.
-/

public section

open MeasureTheory Set
open scoped Pointwise

namespace Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {s t : Set E}

/-- Replacing a convex set `s` by its closure does not change the Haar measure of its Minkowski
sum with a convex set `t`. -/
theorem addHaar_closure_add (hs : Convex ℝ s) (ht : Convex ℝ t) :
    μ (closure s + t) = μ (s + t) := by
  refine le_antisymm ?_ (measure_mono (add_subset_add_right subset_closure))
  rw [← measure_closure_of_null_frontier ((hs.add ht).addHaar_frontier μ)]
  refine measure_mono ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact map_mem_closure₂ continuous_add hx (subset_closure hy) fun _ ha _ hb ↦ add_mem_add ha hb

/-- An unbounded convex set has Haar measure `0` or `∞`, so its real-valued measure is `0`. -/
theorem addHaar_real_eq_zero_of_not_isBounded (hs : Convex ℝ s) (hb : ¬ Bornology.IsBounded s) :
    μ.real s = 0 := by
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff, hs.addHaar_eq_zero_iff_interior_eq_empty]
  refine (interior s).eq_empty_or_nonempty.imp_right fun hi ↦ ?_
  by_contra hfin
  exact hb ((μ.isBounded_iff_measure_ne_top_of_convex hs hi).2 hfin)

end Convex
