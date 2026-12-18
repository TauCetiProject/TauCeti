/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Almost-everywhere inclusion of sets through measures

A set `a` is almost contained in `b` when `a \ b` is null (`MeasureTheory.ae_subset`). When `a` has
finite measure and `b` is null measurable, this is a statement about measures alone: `a` is almost
contained in `b` exactly when `a ∩ b` has the measure of `a`.

## Main declarations

* `TauCeti.ae_subset_iff_measure_inter_eq`: for `a` of finite measure and null measurable `b`,
  `a ≤ᵐ[μ] b ↔ μ (a ∩ b) = μ a`.
* `MeasureTheory.Measure.exists_ae_subset_biUnion_countable_of_nullMeasurableSet` gives a countable
  subfamily that covers each null measurable set in the family almost everywhere.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- A set `a` of finite measure is almost contained in a null measurable set `b` exactly when
`a ∩ b` has the measure of `a`. -/
theorem ae_subset_iff_measure_inter_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : Set α} (hb : NullMeasurableSet b μ) (ha : μ a ≠ ∞) :
    a ≤ᵐ[μ] b ↔ μ (a ∩ b) = μ a := by
  have h := measure_inter_add_sdiff₀ a hb
  rw [ae_subset]
  refine ⟨fun h0 ↦ by rw [h0, add_zero] at h; exact h, fun h' ↦ ?_⟩
  rw [h'] at h
  exact (ENNReal.add_right_inj ha).1 (h.trans (add_zero _).symm)

end TauCeti

open Set Filter

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- For an s-finite measure, a countable subfamily of null measurable sets covers
each member almost everywhere. The null set can depend on the member. -/
theorem Measure.exists_ae_subset_biUnion_countable_of_nullMeasurableSet {ι : Type*}
    (s : ι → Set X)
    (hs : ∀ i, NullMeasurableSet (s i) μ) :
    ∃ t : Set ι, t.Countable ∧ ∀ i, s i ≤ᵐ[μ] ⋃ j ∈ t, s j := by
  let f (i : ι) := toMeasurable μ (s i)
  obtain ⟨D, hD, hc, h⟩ := Measure.exists_ae_subset_biUnion_countable μ
    (C := range f) (by rintro _ ⟨i, rfl⟩; exact measurableSet_toMeasurable _ _)
  obtain ⟨t, rfl, ht⟩ := exists_image_eq_injOn_of_subset_range hD
  have htc := countable_of_injective_of_countable_image ht hc
  have he (i : ι) : f i =ᵐ[μ] s i := (hs i).toMeasurable_ae_eq
  refine ⟨t, htc, fun i ↦ ?_⟩
  have hi := h (f i) (mem_range_self i)
  rw [sUnion_image] at hi
  have hU := ae_eq_set_biUnion htc fun j _ ↦ he j
  filter_upwards [hi, hU.mem_iff] with x hx hxU hxi
  exact hxU.mp (hx (subset_toMeasurable μ _ hxi))

end MeasureTheory
