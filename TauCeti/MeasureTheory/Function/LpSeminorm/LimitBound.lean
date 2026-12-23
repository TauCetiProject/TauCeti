/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Passing `Lʳ` bounds to limits

If quantities `Iᵢ` satisfy `‖Iᵢ‖ₑ ≤ C ‖uᵢ‖_{Lʳ}` with a finite constant `C`, and `Iᵢ → I` while
`uᵢ → g` in `Lʳ`, then `‖I‖ₑ ≤ C ‖g‖_{Lʳ}`
(`TauCeti.enorm_le_of_tendsto_of_tendsto_eLpNorm_sub`), for every exponent `r`. This is the
closing step of norming arguments, where a bound known on a dense class of test functions is
extended to their `Lʳ` limits.

The lemma lives in its own file rather than beside
`TauCeti.tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub` in
`TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality`, which has over fifteen thousand
transitive importers in Tau Ceti.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace TauCeti

/-- A bound `‖Iᵢ‖ₑ ≤ C ‖uᵢ‖_{Lʳ}` with `C < ∞` passes to the limits `Iᵢ → I₀` and `uᵢ → g` in
`Lʳ`, for every exponent `r`, along any nontrivial filter. -/
theorem enorm_le_of_tendsto_of_tendsto_eLpNorm_sub {α E Y ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [TopologicalSpace Y] [ContinuousENorm Y]
    {l : Filter ι} [l.NeBot] {r : ℝ≥0∞} {I : ι → Y} {I₀ : Y} (hI : Tendsto I l (𝓝 I₀))
    {u : ι → α → E} {g : α → E} (hu : Tendsto (fun i ↦ eLpNorm (u i - g) r μ) l (𝓝 0))
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hle : ∀ i, ‖I i‖ₑ ≤ C * eLpNorm (u i) r μ) :
    ‖I₀‖ₑ ≤ C * eLpNorm g r μ := by
  have hnorm : Tendsto (fun i ↦ eLpNorm (u i) r μ) l (𝓝 (eLpNorm g r μ)) := by
    simpa only [sub_zero] using tendsto_eLpNorm_sub_of_tendsto_eLpNorm_sub
      (Y := (0 : α → E)) (by simpa only [eLpNorm_sub_comm] using hu)
  exact le_of_tendsto_of_tendsto hI.eNorm (ENNReal.Tendsto.const_mul hnorm (.inr hC))
    (.of_forall hle)

end TauCeti
