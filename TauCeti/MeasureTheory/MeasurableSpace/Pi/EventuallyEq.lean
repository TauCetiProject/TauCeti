/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Measurable functions of families that agree eventually in each coordinate

Let two families of functions with a common index type agree eventually in each coordinate, along a
filter with the countable intersection property; for example two processes that agree almost surely
at each time. If the index type is uncountable, the families need not agree eventually as a whole.
A measurable function of the family, with values in a countably separated space, still takes the
same value on both eventually (`Measurable.comp_eventuallyEq_of_forall`), because a measurable set
of families depends on countably many coordinates only
(`MeasureTheory.MeasurableSet.eq_preimage_restrict_countable`).
-/

public section

open Filter Set

/-- Let `l` be a filter with the countable intersection property, and let two families `f` and `f'`
agree eventually along `l` in each coordinate. Then a measurable function `g` of the family, with
values in a countably separated space, takes the same value on both eventually. The index type may
be uncountable. -/
theorem Measurable.comp_eventuallyEq_of_forall {Ω ι β : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace β] [MeasurableSpace.CountablySeparated β]
    {l : Filter Ω} [CountableInterFilter l] {g : (∀ i, X i) → β} (hg : Measurable g)
    {f f' : Ω → ∀ i, X i} (h : ∀ i, (fun ω ↦ f ω i) =ᶠ[l] fun ω ↦ f' ω i) :
    (fun ω ↦ g (f ω)) =ᶠ[l] fun ω ↦ g (f' ω) := by
  refine EventuallyEq.of_forall_separating_mem_iff MeasurableSet fun U hU ↦ ?_
  -- The set `g ⁻¹' U` depends on the coordinates in a countable set `I` only.
  obtain ⟨I, u, hI, hu⟩ := MeasureTheory.MeasurableSet.eq_preimage_restrict_countable (hg hU)
  have := hI.to_subtype
  have hmem (x : ∀ i, X i) : g x ∈ U ↔ I.domRestrict x ∈ u := Set.ext_iff.1 hu x
  filter_upwards [eventually_countable_forall.2 fun i : I ↦ h i] with ω hω
  have hff' : I.domRestrict (f ω) = I.domRestrict (f' ω) := funext hω
  rw [hmem, hmem, hff']
