/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Almost everywhere limits of uniformly bounded functions

An almost everywhere limit, along a countably generated filter on a countable index type, of
almost everywhere strongly measurable functions bounded in norm by `C` almost everywhere is again
almost everywhere strongly measurable and bounded in norm by `C` almost everywhere
(`MeasureTheory.aestronglyMeasurable_and_ae_norm_le_of_tendsto_ae`). This is how bounded
measurable coefficient fields of an equation keep their measurability and bound when they are
passed to an almost everywhere limit.
-/

public section

open Filter
open scoped Topology

namespace MeasureTheory

/-- An almost everywhere limit of almost everywhere strongly measurable functions bounded in norm
by `C` almost everywhere is almost everywhere strongly measurable and bounded in norm by `C` almost
everywhere. -/
theorem aestronglyMeasurable_and_ae_norm_le_of_tendsto_ae {α E ι : Type*} {_ : MeasurableSpace α}
    {ν : Measure α} [SeminormedAddCommGroup E] [Countable ι] {l : Filter ι} [l.NeBot]
    [l.IsCountablyGenerated] {a : ι → α → E} {a₀ : α → E}
    (ha : ∀ n, AEStronglyMeasurable (a n) ν) {C : ℝ} (hC : ∀ n, ∀ᵐ t ∂ν, ‖a n t‖ ≤ C)
    (hlim : ∀ᵐ t ∂ν, Tendsto (fun n ↦ a n t) l (𝓝 (a₀ t))) :
    AEStronglyMeasurable a₀ ν ∧ ∀ᵐ t ∂ν, ‖a₀ t‖ ≤ C := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae l ha hlim, ?_⟩
  filter_upwards [hlim, ae_all_iff.2 hC] with t ht hCt using le_of_tendsto' ht.norm hCt

end MeasureTheory
