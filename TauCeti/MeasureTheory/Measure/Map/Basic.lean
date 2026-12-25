/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # The mass of a pushforward measure -/

public section

open Set Topology

namespace MeasureTheory.Measure

/-- An almost everywhere measurable map preserves the total mass of a measure under pushforward. -/
theorem map_apply_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {f : α → β} (hf : AEMeasurable f μ) : μ.map f univ = μ univ := by
  rw [map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ]

/-- A measure on a subtype, finite on compact sets, pushes forward along `Subtype.val` to a measure
that is finite on every compact set contained in the subtype. -/
theorem _root_.IsCompact.measure_map_subtypeVal_lt_top {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X] {p : X → Prop}
    {ν : Measure (Subtype p)} [IsFiniteMeasureOnCompacts ν] {K : Set X} (hK : IsCompact K)
    (hKp : ∀ x ∈ K, p x) : ν.map Subtype.val K < ⊤ := by
  rw [map_apply measurable_subtypeVal hK.isClosed.measurableSet]
  exact (IsInducing.subtypeVal.isCompact_preimage' hK fun x hx ↦ by simpa using hKp x hx)
    |>.measure_lt_top

end MeasureTheory.Measure
