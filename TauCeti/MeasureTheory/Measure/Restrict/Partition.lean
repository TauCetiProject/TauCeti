/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Splitting a measure along a partition

A measure is the sum of its restrictions to the fibers of a measurable countable-valued map.
The restriction to the preimage of a countable set is likewise the sum of the restrictions to the
fibers over this set, which only need to be null-measurable.
For a finite almost-everywhere partition, scaling each restriction by a factor `s i ≤ 1`
splits it into a scaled part and a remainder. This is the form in which mass is matched cell
by cell in transport-plan constructions.

## Main statements

* `MeasureTheory.Measure.eq_sum_smul_restrict_add_sum_one_sub_smul_restrict` — for a finite
  family `A` of null-measurable, pairwise a.e.-disjoint sets covering almost everything, and
  factors `s i ≤ 1`, `μ = ∑ i, s i • μ.restrict (A i) + ∑ i, (1 - s i) • μ.restrict (A i)`.
* `MeasureTheory.Measure.sum_restrict_preimage_singleton` — the sum of the restrictions to
  the fibers of a measurable countable-valued map recovers the measure.
* `MeasureTheory.Measure.restrict_preimage_eq_sum` — the restriction to the preimage of a countable
  set is the sum of the restrictions to the fibers over this set, if these are null-measurable.
* `MeasureTheory.tsum_measure_preimage_singleton₀` — under the same hypotheses, the masses of the
  fibers sum to the mass of the preimage.
* `MeasureTheory.Measure.ae_restrict_preimage_singleton` — on a fiber, the index is almost
  everywhere equal to the fiber label.
-/

public section

open Function Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- Splitting each piece of a finite almost-everywhere partition by a factor `s i ≤ 1` splits the
measure into a scaled part and a remainder. -/
theorem eq_sum_smul_restrict_add_sum_one_sub_smul_restrict {Z : Type*} [MeasurableSpace Z]
    {μ : Measure Z} {ι : Type*} [Fintype ι] {A : ι → Set Z}
    (hAm : ∀ i, NullMeasurableSet (A i) μ) (hAd : Pairwise (AEDisjoint μ on A))
    (hAu : (⋃ i, A i) =ᵐ[μ] univ) {s : ι → ℝ≥0∞} (hs : ∀ i, s i ≤ 1) :
    μ = ∑ i, s i • μ.restrict (A i) + ∑ i, (1 - s i) • μ.restrict (A i) := by
  rw [← Finset.sum_add_distrib]
  conv_lhs => rw [← restrict_univ (μ := μ), ← restrict_congr_set hAu, restrict_iUnion_ae hAd hAm,
    sum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_smul, add_tsub_cancel_of_le (hs i), one_smul]

/-- Almost every point for the measure restricted to a fibre has that fibre's index. -/
theorem ae_restrict_preimage_singleton {α ι : Type*}
    [MeasurableSpace α] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {iα : α → ι} (μ : Measure α) (hi : Measurable iα) (i : ι) :
    ∀ᵐ x ∂μ.restrict (iα ⁻¹' {i}), iα x = i :=
  ae_restrict_mem (hi (measurableSet_singleton i))

/-- Summing the restrictions to the fibres of a countable-valued measurable map recovers
the measure. -/
theorem sum_restrict_preimage_singleton {α ι : Type*}
    [MeasurableSpace α] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    {iα : α → ι} (μ : Measure α) (hi : Measurable iα) :
    Measure.sum (fun i ↦ μ.restrict (iα ⁻¹' {i})) = μ := by
  have hu : (⋃ i : ι, iα ⁻¹' {i}) = univ := by
    refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨iα x, rfl⟩
  rw [← Measure.restrict_iUnion, hu, Measure.restrict_univ]
  · intro i j hij
    exact (disjoint_singleton.2 hij).preimage iα
  · exact fun i ↦ hi (measurableSet_singleton i)

/-- The restriction of a measure to the preimage of a countable set is the sum of its restrictions
to the fibres over this set, if these are null-measurable. No measurable structure is needed on the
codomain. -/
theorem restrict_preimage_eq_sum {α β : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → β}
    {s : Set β} (hs : s.Countable) (hf : ∀ y ∈ s, NullMeasurableSet (f ⁻¹' {y}) μ) :
    μ.restrict (f ⁻¹' s) = sum fun y : s ↦ μ.restrict (f ⁻¹' {↑y}) := by
  have := hs.to_subtype
  rw [← restrict_iUnion_ae
    (fun y z hyz ↦ (pairwise_disjoint_fiber f (Subtype.coe_ne_coe.2 hyz)).aedisjoint)
    fun y ↦ hf y y.property, ← preimage_iUnion, iUnion_of_singleton_coe]

end MeasureTheory.Measure

/-- The masses of the fibres of `f` over a countable set sum to the mass of the preimage of this
set, if these fibres are null-measurable. This is the version of
`MeasureTheory.tsum_measure_preimage_singleton` for null-measurable fibres. -/
theorem MeasureTheory.tsum_measure_preimage_singleton₀ {α β : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set β} (hs : s.Countable) {f : α → β}
    (hf : ∀ y ∈ s, NullMeasurableSet (f ⁻¹' {y}) μ) :
    ∑' y : s, μ (f ⁻¹' {↑y}) = μ (f ⁻¹' s) := by
  rw [← biUnion_preimage_singleton, measure_biUnion₀ hs
    (fun y _ z _ hyz ↦ (pairwise_disjoint_fiber f hyz).aedisjoint) hf]
