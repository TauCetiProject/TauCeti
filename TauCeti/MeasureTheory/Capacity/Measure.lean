/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import TauCeti.MeasureTheory.Capacity.Basic
public import TauCeti.MeasureTheory.MeasurableSpace.PavingAnalytic.Measurable

import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# The capacity of a finite measure and universal measurability

A finite measure `μ`, extended to all sets as an outer measure, is a capacity for the paving of
measurable sets. Its capacitable sets are exactly the null-measurable sets. By Choquet's
capacitability theorem the analytic sets for the paving of measurable sets are therefore
null-measurable for every finite measure, hence for every s-finite measure. The same holds for
their projections along a standard Borel space.

## Main definitions

* `MeasureTheory.Measure.capacity`: the capacity of a finite measure.

## Main statements

* `MeasureTheory.Measure.isCapacitable_capacity_iff`: the capacitable sets for the capacity of `μ`
  are the `μ`-null-measurable sets.
* `TauCeti.IsPavingAnalytic.nullMeasurableSet`, `TauCeti.IsMeasurableAnalytic.nullMeasurableSet`:
  analytic sets of a measurable space are universally measurable.
* `TauCeti.IsPavingAnalytic.nullMeasurableSet_fst`,
  `TauCeti.IsPavingAnalytic.nullMeasurableSet_snd`: the projections of analytic sets along a second
  countable linear order with compact closed intervals are universally measurable.
* `TauCeti.IsMeasurableAnalytic.nullMeasurableSet_fst`,
  `TauCeti.IsMeasurableAnalytic.nullMeasurableSet_snd`: so are the projections along a standard
  Borel space of measurably analytic sets.

## References

* S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*, CRC Press, 1992,
  Chapter 1.

## Provenance

Adapted from brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/Choquet/Capacity.lean` by Rémy Degenne, with code by Yongxi Lin, declarations
`Measure.capacity`, `Measure.isCapacitable_capacity_iff`, `IsPavingAnalytic.nullMeasurableSet` and
the null-measurability results which follow it.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

variable {𝓧 𝓨 ι : Type*} [MeasurableSpace 𝓧] {s : Set 𝓧}

namespace MeasureTheory.Measure

/-- The capacity of a finite measure, for the paving of measurable sets. -/
def capacity (μ : Measure 𝓧) [IsFiniteMeasure μ] : Capacity {s : Set 𝓧 | MeasurableSet s} where
  capacityOf s := μ s
  mono' _ _ hst := measure_mono hst
  capacityOf_iUnion _ hf := hf.measure_iUnion
  capacityOf_iInter _ hf hfp :=
    hf.measure_iInter (fun n ↦ (hfp n).nullMeasurableSet) ⟨0, measure_ne_top μ _⟩

/-- The capacity of a finite measure `μ` is `μ`. -/
@[simp]
theorem capacity_apply (μ : Measure 𝓧) [IsFiniteMeasure μ] (s : Set 𝓧) : μ.capacity s = μ s := (rfl)

/-- For the capacity of a finite measure, the capacitable sets are the null-measurable sets. -/
theorem isCapacitable_capacity_iff {μ : Measure 𝓧} [IsFiniteMeasure μ] :
    IsCapacitable μ.capacity s ↔ NullMeasurableSet s μ := by
  have h_closure : countableInfClosure {t : Set 𝓧 | MeasurableSet t} = {t | MeasurableSet t} :=
    countableInfClosure_eq_self.mpr (.of_iInf_mem fun _ ↦ .iInter)
  simp only [isCapacitable_iff, h_closure, capacity_apply, mem_ofPred_eq]
  refine ⟨fun hs ↦ ?_, fun hs a ha ↦ ?_⟩
  · rcases eq_or_ne (μ s) 0 with h0 | h0
    · exact .of_null h0
    obtain ⟨u, -, hu, hu_tendsto⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.mpr h0)
    choose t ht hts hut using fun n ↦ hs (u n) (hu n).2
    have h_le : μ s ≤ μ (⋃ n, t n) := le_of_tendsto' hu_tendsto fun n ↦
      (hut n).trans (measure_mono (subset_iUnion t n))
    exact (MeasurableSet.iUnion ht).nullMeasurableSet.congr <| ae_eq_of_subset_of_measure_ge
      (iUnion_subset hts) h_le (MeasurableSet.iUnion ht).nullMeasurableSet (measure_ne_top μ s)
  · obtain ⟨t, hts, ht, h_ae⟩ := hs.exists_measurable_subset_ae_eq
    exact ⟨t, ht, hts, (measure_congr h_ae ▸ ha).le⟩

end MeasureTheory.Measure

namespace TauCeti

variable {μ : Measure 𝓧} [SFinite μ]

/-- An analytic set for the paving of measurable sets is null-measurable for every s-finite
measure. -/
theorem IsPavingAnalytic.nullMeasurableSet (hs : IsPavingAnalytic {t | MeasurableSet t} s) :
    NullMeasurableSet s μ := by
  -- reduce to the finite measure `μ.toFinite`, which has the same null sets as `μ`
  refine NullMeasurableSet.mono_ac ?_ (absolutelyContinuous_toFinite μ)
  exact Measure.isCapacitable_capacity_iff.mp (hs.isCapacitable MeasurableSet.empty
    (fun _ ht _ ht' ↦ MeasurableSet.inter ht ht') fun _ ht _ ht' ↦ MeasurableSet.union ht ht')

/-- Let `ι` be a second countable linear order whose closed intervals are compact. The projection on
the first coordinate of an analytic set of `𝓧 × ι`, for the paving of measurable sets, is
null-measurable for every s-finite measure. -/
theorem IsPavingAnalytic.nullMeasurableSet_fst [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι]
    [BorelSpace ι] {t : Set (𝓧 × ι)} (ht : IsPavingAnalytic {A | MeasurableSet A} t) :
    NullMeasurableSet (Prod.fst '' t) μ :=
  (isPavingAnalytic_fst_of_image2_prod_measurableSet_Icc
    (isPavingAnalytic_image2_prod_measurableSet_Icc_iff.mpr ht)).nullMeasurableSet

/-- Let `ι` be a second countable linear order whose closed intervals are compact. The projection on
the second coordinate of an analytic set of `ι × 𝓧`, for the paving of measurable sets, is
null-measurable for every s-finite measure. -/
theorem IsPavingAnalytic.nullMeasurableSet_snd [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [CompactIccSpace ι] [MeasurableSpace ι]
    [BorelSpace ι] {t : Set (ι × 𝓧)} (ht : IsPavingAnalytic {A | MeasurableSet A} t) :
    NullMeasurableSet (Prod.snd '' t) μ := by
  have h_swap : IsPavingAnalytic {A | MeasurableSet A} (Prod.swap ⁻¹' t) :=
    (ht.preimage Prod.swap).mono <| by
      rintro _ ⟨A, hA, rfl⟩
      exact MeasurableSet.preimage hA measurable_swap
  have h := h_swap.nullMeasurableSet_fst (μ := μ)
  rwa [← image_swap_eq_preimage_swap, image_image] at h

/-- A measurably analytic set is null-measurable for every s-finite measure. -/
theorem IsMeasurableAnalytic.nullMeasurableSet (hs : IsMeasurableAnalytic s) :
    NullMeasurableSet s μ :=
  (isPavingAnalytic_measurableSet_iff.mpr hs).nullMeasurableSet

/-- The projection on the first coordinate of a measurably analytic set of `𝓧 × 𝓨`, with `𝓨` a
standard Borel space, is null-measurable for every s-finite measure. -/
theorem IsMeasurableAnalytic.nullMeasurableSet_fst [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨]
    {t : Set (𝓧 × 𝓨)} (ht : IsMeasurableAnalytic t) : NullMeasurableSet (Prod.fst '' t) μ :=
  ht.fst.nullMeasurableSet

/-- The projection on the second coordinate of a measurably analytic set of `𝓨 × 𝓧`, with `𝓨` a
standard Borel space, is null-measurable for every s-finite measure. -/
theorem IsMeasurableAnalytic.nullMeasurableSet_snd [MeasurableSpace 𝓨] [StandardBorelSpace 𝓨]
    {t : Set (𝓨 × 𝓧)} (ht : IsMeasurableAnalytic t) : NullMeasurableSet (Prod.snd '' t) μ := by
  have h := (ht.preimage measurable_swap).nullMeasurableSet_fst (μ := μ)
  rwa [← image_swap_eq_preimage_swap, image_image] at h

end TauCeti
