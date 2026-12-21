/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Pushing a measure on a subset forward to the ambient space

Let `μ` be a measure on a subset `Ω` of a topological space `X`, viewed as a type, and finite on
compact subsets of `Ω`. Its pushforward `μ.map (↑)` to `X` need not be finite on compact subsets of
`X`, since these can reach outside `Ω`. It is finite on every measurable set contained in a compact
subset of `Ω` (`MeasureTheory.Measure.map_subtypeVal_apply_ne_top`). A typical use: a measure on
an open set `Ω ⊆ ℝⁿ` containing a closed ball pushes forward to a measure finite on the open ball.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- Let `μ` be a measure on a subset `Ω` of `X`, finite on compact sets. Pushed forward to `X`, it
is finite on every measurable set `s` contained in a compact subset `K` of `Ω`. -/
theorem map_subtypeVal_apply_ne_top {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {Ω : Set X} (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] {s K : Set X}
    (hs : MeasurableSet s) (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hsK : s ⊆ K) :
    μ.map (↑) s ≠ ∞ := by
  rw [map_apply measurable_subtypeVal hs]
  have hK' : IsCompact (((↑) : Ω → X) ⁻¹' K) := by
    rwa [Subtype.isCompact_iff, image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hKΩ hx⟩, rfl⟩]
  exact ((measure_mono (preimage_mono hsK)).trans_lt hK'.measure_lt_top).ne

end MeasureTheory.Measure
