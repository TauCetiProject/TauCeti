/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Restricted pushforwards equal to a scaled measure

For a map `f` that is almost everywhere measurable on `A`, the pushforward of `μ.restrict A`
along `f` gives a measurable set `B` the mass `μ (A ∩ f ⁻¹' B)`
(`MeasureTheory.Measure.map_restrict_apply`). It therefore equals `c • ν` exactly when
`μ (A ∩ f ⁻¹' B) = c * ν B` for every measurable `B`
(`MeasureTheory.Measure.map_restrict_eq_smul_iff`). Read with `c = μ A` and a probability
measure `ν`, this says that `f` has law `ν` on the event `A` and is independent of that event.
The forward direction alone, with the intersection written the other way round, is
`TauCeti.measure_preimage_inter_eq_of_map_restrict_eq_smul`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {f : α → β}
  {A : Set α}

/-- The pushforward of `μ.restrict A` along a map `f` that is almost everywhere measurable on `A`
gives a measurable set `B` the mass `μ (A ∩ f ⁻¹' B)`. -/
theorem map_restrict_apply (hf : AEMeasurable f (μ.restrict A)) {B : Set β}
    (hB : MeasurableSet B) : (μ.restrict A).map f B = μ (A ∩ f ⁻¹' B) := by
  rw [map_apply_of_aemeasurable hf hB, restrict_apply₀ (hf.nullMeasurable hB), inter_comm]

/-- For a map `f` that is almost everywhere measurable on `A`, the pushforward of `μ.restrict A`
along `f` is `c • ν` exactly when `μ (A ∩ f ⁻¹' B) = c * ν B` for every measurable set `B`. -/
theorem map_restrict_eq_smul_iff (hf : AEMeasurable f (μ.restrict A)) {ν : Measure β}
    {c : ℝ≥0∞} :
    (μ.restrict A).map f = c • ν ↔ ∀ B, MeasurableSet B → μ (A ∩ f ⁻¹' B) = c * ν B := by
  refine Measure.ext_iff.trans (forall₂_congr fun B hB => ?_)
  rw [map_restrict_apply hf hB, smul_apply, smul_eq_mul]

end MeasureTheory.Measure
