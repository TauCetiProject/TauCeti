/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Measures finite on compact sets

`LocallyFiniteMeasure` bundles finiteness on compact sets and inherits its measurable structure
from measure evaluation. On locally compact spaces this finiteness condition is equivalent to
`IsLocallyFiniteMeasure`.
-/

public section

open MeasureTheory

namespace TauCeti

/-- A measure finite on compact sets. On a locally compact space this is locally finite. -/
@[ext]
structure LocallyFiniteMeasure (S : Type*) [TopologicalSpace S] [MeasurableSpace S] where
  /-- The underlying measure. -/
  toMeasure : Measure S
  /-- Compact sets have finite mass. -/
  finiteOnCompacts : IsFiniteMeasureOnCompacts toMeasure

namespace LocallyFiniteMeasure

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S]

instance : CoeOut (LocallyFiniteMeasure S) (Measure S) := ⟨toMeasure⟩

instance (μ : LocallyFiniteMeasure S) : IsFiniteMeasureOnCompacts (μ : Measure S) :=
  μ.finiteOnCompacts

instance : MeasurableSpace (LocallyFiniteMeasure S) :=
  MeasurableSpace.comap toMeasure inferInstance

/-- Measurability of a family of measures finite on compact sets is tested on its measures. -/
theorem measurable_iff {Ω : Type*} [MeasurableSpace Ω] {N : Ω → LocallyFiniteMeasure S} :
    Measurable N ↔ Measurable fun ω ↦ (N ω : Measure S) :=
  measurable_comap_iff

/-- Forgetting finiteness on compact sets is measurable. -/
@[fun_prop]
theorem measurable_toMeasure : Measurable (fun μ : LocallyFiniteMeasure S ↦ (μ : Measure S)) :=
  comap_measurable toMeasure

end LocallyFiniteMeasure

end TauCeti
