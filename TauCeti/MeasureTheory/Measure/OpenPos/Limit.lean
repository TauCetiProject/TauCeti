/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Almost everywhere bounds and limits within open sets

For a measure positive on nonempty open sets, a limit within an open set
inherits an almost everywhere lower bound valid near the limiting point.
-/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace IsOpen

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
  [μ.IsOpenPosMeasure] {s t : Set X}

/-- A lower bound holding almost everywhere on a neighbourhood passes to a limit
within an open set accumulating at the point, in particular to a punctured limit. -/
theorem le_of_ae_le_of_tendsto {Y : Type*} [TopologicalSpace Y] [Preorder Y]
    [ClosedIciTopology Y] {f : X → Y} {x : X} {c b : Y} (hs : IsOpen s)
    (hx : x ∈ closure s) (ht : t ∈ 𝓝 x) (h : ∀ᵐ y ∂μ.restrict t, c ≤ f y)
    (hf : Tendsto f (𝓝[s] x) (𝓝 b)) : c ≤ b := by
  have := hs.neBot_nhdsWithin_inf_ae (μ := μ) hx
  refine isClosed_Ici.mem_of_tendsto (hf.mono_left (inf_le_left (b := ae μ))) ?_
  exact h.filter_mono ((le_inf inf_le_right
    (inf_le_left.trans (nhdsWithin_le_nhds.trans (le_principal_iff.2 ht)))).trans le_ae_restrict)

end IsOpen
