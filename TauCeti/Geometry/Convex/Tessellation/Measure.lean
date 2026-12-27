/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Convex.Tessellation.Basic

import Mathlib.Analysis.Convex.Measure

/-!
# The cells of a tessellation partition every Haar measure

Two distinct cells of a tessellation of a finite-dimensional real normed space meet only in the
frontier of either, a convex set's frontier, which is null for every additive Haar measure `μ`.
The cells cover the space and are countably many, so they partition `μ` up to null sets: for
every set `S`, the measures `μ (S ∩ K)` over the cells `K` add up to `μ S`. This is the
deterministic input of the mean volume of the typical cell of a stationary random tessellation.

## Main results

* `TauCeti.IsTessellation.aedisjoint`: distinct cells of a tessellation are almost everywhere
  disjoint.
* `TauCeti.IsTessellation.tsum_measure_inter`: the measures of the parts of a set in the cells of
  a tessellation add up to its measure.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

namespace TauCeti.IsTessellation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
  {T : Set (NonemptyCompacts E)}

/-- Two distinct cells of a tessellation meet in a null set for every additive Haar measure: their
intersection lies in the frontier of the first cell, which is convex. -/
theorem aedisjoint (hT : IsTessellation T) {K L : NonemptyCompacts E} (hK : K ∈ T) (hL : L ∈ T)
    (hKL : K ≠ L) : AEDisjoint μ (K : Set E) L :=
  measure_mono_null (fun x (hx : x ∈ (K : Set E) ∩ L) ↦ show x ∈ frontier (K : Set E) from
      ⟨subset_closure hx.1, fun hint ↦
        disjoint_left.1 (hT.disjoint_interior_of_ne hK hL hKL) hint hx.2⟩)
    ((hT.convex K hK).addHaar_frontier μ)

/-- **The cells of a tessellation partition a Haar measure**: for every set `S`, the measures of
its parts `S ∩ K` in the cells `K` of a tessellation add up to the measure of `S`. -/
theorem tsum_measure_inter (hT : IsTessellation T) (S : Set E) :
    ∑' K : T, μ (S ∩ (K : NonemptyCompacts E)) = μ S := by
  have := hT.countable.to_subtype
  -- Replacing `S` by a measurable hull changes neither side, since the cells are measurable.
  have hS (K : T) : μ (S ∩ (K : NonemptyCompacts E)) =
      μ (toMeasurable μ S ∩ (K : NonemptyCompacts E)) :=
    (Measure.measure_toMeasurable_inter_of_sfinite K.val.isCompact.measurableSet S).symm
  rw [tsum_congr hS, ← measure_toMeasurable S, ← measure_iUnion₀, ← inter_iUnion, iUnion_subtype,
    hT.biUnion_eq_univ, inter_univ]
  · refine fun K L hKL ↦ (hT.aedisjoint μ K.property L.property (Subtype.coe_injective.ne hKL)).mono
      inter_subset_right inter_subset_right
  · exact fun K ↦ ((measurableSet_toMeasurable μ S).inter K.val.isCompact.measurableSet)
      |>.nullMeasurableSet

end TauCeti.IsTessellation
