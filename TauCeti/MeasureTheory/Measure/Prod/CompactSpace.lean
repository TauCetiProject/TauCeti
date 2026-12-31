/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Marginals of measures on a product with a compact factor

The first marginal of a measure on `α × β` that is finite on compact sets need not be finite on
compact sets, since the cylinder over a compact set need not be compact. It is when `β` is compact.
-/

public section

namespace MeasureTheory.Measure

/-- If `β` is compact, then the first marginal of a measure on `α × β` that is finite on compact
sets is finite on compact sets. -/
instance isFiniteMeasureOnCompacts_fst {α β : Type*} [TopologicalSpace α] [R1Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [CompactSpace β]
    [MeasurableSpace β] {μ : Measure (α × β)} [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts μ.fst :=
  isFiniteMeasureOnCompacts_fst_iff.2 fun _ hK ↦ (hK.prod isCompact_univ).measure_lt_top

end MeasureTheory.Measure
