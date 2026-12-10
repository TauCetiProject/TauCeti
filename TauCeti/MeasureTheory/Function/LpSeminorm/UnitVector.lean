/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Unit vectors of `ℓ¹` at a measurable index

For a measurable `U : Ω → ℕ`, the map `x ↦ e_(U x)` to the unit vectors of `ℓ¹` is strongly
measurable (`TauCeti.stronglyMeasurable_lp_single`) and, having norm one, essentially bounded
(`TauCeti.memLp_top_lp_single`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {U : Ω → ℕ}

/-- The unit vector of `ℓ¹` at a measurable index is a strongly measurable function. -/
theorem stronglyMeasurable_lp_single (hU : Measurable U) :
    StronglyMeasurable fun x => (lp.single 1 (U x) 1 : lp (fun _ : ℕ => ℝ) 1) :=
  (StronglyMeasurable.of_discrete
    (f := fun k : ℕ => (lp.single 1 k 1 : lp (fun _ : ℕ => ℝ) 1))).comp_measurable hU

/-- The unit vector of `ℓ¹` at a measurable index is essentially bounded. -/
theorem memLp_top_lp_single (hU : Measurable U) :
    MemLp (fun x => (lp.single 1 (U x) 1 : lp (fun _ : ℕ => ℝ) 1)) ∞ μ :=
  memLp_top_of_bound (stronglyMeasurable_lp_single hU).aestronglyMeasurable 1
    (.of_forall fun x => by simp [lp.norm_single])

end TauCeti
