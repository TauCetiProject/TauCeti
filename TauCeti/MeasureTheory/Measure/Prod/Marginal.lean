/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Finiteness of first marginals

The first marginal of a measure on `α × β` can fail to inherit finiteness properties of the measure.
This file provides instances for cases in which it is finite on compact sets or σ-finite.

* `MeasureTheory.Measure.isFiniteMeasureOnCompacts_fst`: the first marginal of a measure that is
  finite on compact sets need not be finite on compact sets, since the cylinder over a compact set
  need not be compact. It is when `β` is compact.
* `MeasureTheory.Measure.sigmaFinite_fst_restrict`, `MeasureTheory.Measure.sigmaFinite_fst_smul`:
  if the first marginal of a measure is σ-finite, then so are those of its restrictions and of its
  finite multiples.
-/

public section

open scoped NNReal

namespace MeasureTheory.Measure

/-- If `β` is compact, then the first marginal of a measure on `α × β` that is finite on compact
sets is finite on compact sets. -/
instance isFiniteMeasureOnCompacts_fst {α β : Type*} [TopologicalSpace α] [R1Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [TopologicalSpace β] [CompactSpace β]
    [MeasurableSpace β] {μ : Measure (α × β)} [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts μ.fst :=
  isFiniteMeasureOnCompacts_fst_iff.2 fun _ hK ↦ (hK.prod isCompact_univ).measure_lt_top

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- If the first marginal of `ρ` is σ-finite, then so is that of its restriction to any set. -/
instance sigmaFinite_fst_restrict (ρ : Measure (α × β)) [SigmaFinite ρ.fst] (s : Set (α × β)) :
    SigmaFinite (ρ.restrict s).fst :=
  sigmaFinite_of_le ρ.fst (map_mono restrict_le_self measurable_fst)

/-- If the first marginal of `ρ` is σ-finite, then so is that of any finite multiple of `ρ`. -/
instance sigmaFinite_fst_smul (ρ : Measure (α × β)) [SigmaFinite ρ.fst] (c : ℝ≥0) :
    SigmaFinite (c • ρ).fst := by
  rw [fst_smul]
  infer_instance

end MeasureTheory.Measure
