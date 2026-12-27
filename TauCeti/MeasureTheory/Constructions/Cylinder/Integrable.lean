/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.DependsOn
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of functions of finitely many coordinates

On a product of finite spaces with measurable singletons, a function depending on finitely many
coordinates takes finitely many values, each on a measurable set, so it is integrable for every
finite measure (`DependsOn.integrable`). The product itself may be infinite. Measurability of such
functions is `DependsOn.measurable` in `TauCeti.MeasureTheory.Constructions.Cylinder.Events`.
-/

public section

open MeasureTheory

/-- On a product of finite spaces with measurable singletons, a function depending on finitely many
coordinates is integrable for every finite measure. -/
theorem DependsOn.integrable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    [∀ i, Finite (X i)] [∀ i, MeasurableSingletonClass (X i)] {E : Type*} [NormedAddCommGroup E]
    {μ : Measure (∀ i, X i)} [IsFiniteMeasure μ] {f : (∀ i, X i) → E} {Δ : Set ι}
    (hf : DependsOn f Δ) (hΔ : Δ.Finite) : Integrable f μ := by
  have : Finite Δ := hΔ.to_subtype
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.mp hf
  exact (Integrable.of_finite (μ := μ.map Δ.domRestrict)).comp_measurable
    (Set.measurable_restrict _)
