/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Convolution preserves null singletons

On an additive group with measurable addition and measurable singletons, the convolution
`μ ∗ ν` of a measure `μ` with null singletons and an s-finite measure `ν` has null singletons
(`MeasureTheory.instNullSingletonClassConv`).
-/

public section

namespace MeasureTheory

/-- The convolution of a measure with null singletons with an s-finite measure on an additive
group has null singletons: the mass of `{x}` is the average over `y` of the mass of `{x - y}`. -/
instance instNullSingletonClassConv {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableSingletonClass G] {μ ν : Measure G} [SFinite μ] [SFinite ν]
    [NullSingletonClass μ] : NullSingletonClass (μ ∗ ν) :=
  ⟨fun x ↦ by
    have hs : MeasurableSet ((fun p : G × G ↦ p.1 + p.2) ⁻¹' {x}) :=
      measurable_add (measurableSet_singleton x)
    rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_singleton x),
      Measure.prod_apply_symm hs]
    have hfib (y : G) : (fun z ↦ (z, y)) ⁻¹' ((fun p : G × G ↦ p.1 + p.2) ⁻¹' {x}) =
        {x - y} := by
      ext z
      simp [eq_sub_iff_add_eq]
    simp [hfib]⟩

end MeasureTheory
