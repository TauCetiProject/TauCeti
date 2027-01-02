/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Constructions.Cylinder.Events

/-!
# Absolute continuity on a product space is decided on countably many coordinates

Every event of the product σ-algebra on `∀ i, X i` depends on countably many coordinates. Hence a
measure `μ` on an arbitrary product is absolutely continuous with respect to `ν` as soon as this
holds for the images of `μ` and `ν` under the restriction to every countable set of coordinates.
The index set may be uncountable, the factors are arbitrary measurable spaces, and the measures
need not be finite. Absolute continuity on every finite set of coordinates would not be enough: two
infinite products of equivalent measures can be mutually singular.

## Main results

* `MeasureTheory.Measure.absolutelyContinuous_iff_forall_countable_map_domRestrict`: `μ ≪ ν` if and
  only if `μ.map I.domRestrict ≪ ν.map I.domRestrict` for every countable set `I` of coordinates.
-/

public section

namespace MeasureTheory.Measure

/-- A measure `μ` on a product space is absolutely continuous with respect to `ν` if and only if,
for every countable set `I` of coordinates, the image of `μ` under the restriction to `I` is
absolutely continuous with respect to the image of `ν`. -/
theorem absolutelyContinuous_iff_forall_countable_map_domRestrict {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ ν : Measure (∀ i, X i)} :
    μ ≪ ν ↔ ∀ I : Set ι, I.Countable → μ.map I.domRestrict ≪ ν.map I.domRestrict := by
  have hmeas (I : Set ι) : Measurable (I.domRestrict : (∀ i, X i) → ∀ i : I, X i) := by fun_prop
  refine ⟨fun h I _ ↦ h.map (hmeas I), fun h ↦ .mk fun s hs hνs ↦ ?_⟩
  obtain ⟨I, t, hI, rfl⟩ := MeasurableSet.eq_preimage_restrict_countable hs
  -- The event is the preimage of a measurable set, as it is measurable and determined by `I`.
  have hst : MeasurableSet[cylinderEvents (X := X) I] (I.domRestrict ⁻¹' t) :=
    TauCeti.MeasureTheory.measurableSet_cylinderEvents_iff_dependsOn.2 ⟨hs, fun x y hxy ↦ by
      have hr : I.domRestrict x = I.domRestrict y := funext fun i ↦ hxy i i.property
      simp only [Set.mem_preimage, hr]⟩
  rw [TauCeti.MeasureTheory.cylinderEvents_eq_comap_domRestrict] at hst
  obtain ⟨t', ht', hpre⟩ := hst
  rw [← hpre, ← map_apply (hmeas I) ht'] at hνs ⊢
  exact h I hI hνs

end MeasureTheory.Measure
