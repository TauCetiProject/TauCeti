/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Dynamics.Ergodic.InducedMap
import TauCeti.Data.ENat.ENNReal

/-!
# Kac's formula for noninvertible maps

For a measure-preserving map `T` of a finite measure space, not necessarily invertible, and a
measurable set `A`, the extended integral of the positive return time over `A` is the measure of
the set of points whose forward orbit meets `A`:

`∫⁻ x in A, positiveReturnTime T A x ∂μ = μ (⋃ n, T^[n] ⁻¹' A)`
(`TauCeti.lintegral_positiveReturnTime_eq_measure_iUnion_preimage`).

For ergodic `T` and `μ A ≠ 0` this set is conull, so the integral is `μ univ`, and `1` for a
probability measure (`TauCeti.lintegral_positiveReturnTime_eq_one`); the real form with
finiteness and integrability is Kac's lemma `TauCeti.kac_return_time_integral`. Conullness is
`Ergodic.measure_iUnion_preimage_iterate_eq_measure_univ`.

The proof telescopes. Let `G n = firstEntrySet T A univ n` be the set of points avoiding `A` at
the times `0, …, n - 1`. Splitting `T⁻¹ (G n)` according to `A` gives
`T⁻¹ (G n) ∩ A = A ∩ {n < positiveReturnTime T A}` and `T⁻¹ (G n) \ A = G (n + 1)`, so measure
preservation gives

`μ univ = ∑_{k < n} μ (A ∩ {k < positiveReturnTime T A}) + μ (G n)`.

The sets `G n` decrease to the set of points that never visit `A`, the complement of
`⋃ n, T^[n] ⁻¹' A`, and the layer-cake formula `TauCeti.lintegral_positiveReturnTime_eq_tsum`
finishes the proof.

## Main results

* `Ergodic.measure_iUnion_preimage_iterate_eq_measure_univ`: for ergodic `T` and `μ A ≠ 0`, the
  forward saturation `⋃ n, T^[n] ⁻¹' A` is conull.
* `TauCeti.measure_univ_eq_sum_add_firstEntrySet`: the telescoped identity above, the case
  `B = univ` of `TauCeti.measure_eq_sum_preimage_firstEntrySet_inter_add`.
* `TauCeti.lintegral_positiveReturnTime_eq_measure_iUnion_preimage`.
* `TauCeti.lintegral_positiveReturnTime_eq_measure_univ`,
  `TauCeti.lintegral_positiveReturnTime_eq_one`, `TauCeti.kac_return_time_integral`.

## References

* M. Kac, *On the notion of recurrence in discrete stochastic processes*, Bull. Amer. Math. Soc.
  53 (1947), 1002–1010.
* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), the section on
  induced transformations (Theorem 1.7, p. 28) and Kac's formula, which follows it there.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Ergodic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {A : Set X}

/-- For ergodic `T` of a finite measure space and measurable `A` with `μ A ≠ 0`, the forward
saturation `⋃ n, T^[n] ⁻¹' A` of `A` has full measure. -/
theorem measure_iUnion_preimage_iterate_eq_measure_univ [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    μ (⋃ n, T^[n] ⁻¹' A) = μ univ := by
  set B : Set X := ⋃ n, T^[n] ⁻¹' A
  have hB : MeasurableSet B := MeasurableSet.iUnion fun n ↦ hT.measurable.iterate n hA
  have hsub : T ⁻¹' B ⊆ B := fun x hx ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨n + 1, by rwa [mem_preimage, Function.iterate_succ_apply]⟩
  rcases hT.ae_empty_or_univ_of_preimage_ae_le hB.nullMeasurableSet
    (LE.le.eventuallySubset hsub) with h | h
  · have h0 : μ B = 0 := by rw [measure_congr h, measure_empty]
    exact absurd (measure_mono_null (fun x hx ↦ mem_iUnion.2 ⟨0, hx⟩) h0) hμA
  · rw [measure_congr h]

end Ergodic

namespace TauCeti

variable {X : Type*} {T : X → X} {A : Set X}

/-- The points of `T⁻¹ (firstEntrySet T A univ n)` lying in `A` are the points of `A` with return
time greater than `n`. -/
theorem preimage_firstEntrySet_univ_inter (n : ℕ) :
    T ⁻¹' firstEntrySet T A univ n ∩ A = {x | (n : ℕ∞) < positiveReturnTime T A x} ∩ A := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_firstEntrySet_iff, mem_univ, and_true,
    mem_ofPred_eq, lt_positiveReturnTime_iff, ← Function.iterate_succ_apply]
  refine and_congr_left fun _ ↦ ⟨fun h i hi hin ↦ ?_, fun h i hi ↦ h (i + 1) (by omega) hi⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi.ne'
  exact h j (by omega)

/-- The points avoiding `A` at every time are the complement of the forward saturation of `A`. -/
theorem iInter_firstEntrySet_univ :
    ⋂ n, firstEntrySet T A univ n = (⋃ n, T^[n] ⁻¹' A)ᶜ := by
  ext x
  simp only [mem_iInter, mem_firstEntrySet_iff, mem_univ, and_true, compl_iUnion]
  exact ⟨fun h n ↦ h (n + 1) n (by omega), fun h _ i _ ↦ h i⟩

variable [MeasurableSpace X] {μ : Measure X}

/-- **Telescoped Kac identity.** For a measure-preserving map and a measurable set `A`,
`μ univ = ∑_{k < n} μ (A ∩ {k < positiveReturnTime T A}) + μ (firstEntrySet T A univ n)`. -/
theorem measure_univ_eq_sum_add_firstEntrySet (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (n : ℕ) :
    μ univ = ∑ k ∈ Finset.range n, μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A) +
      μ (firstEntrySet T A univ n) := by
  simpa only [preimage_firstEntrySet_univ_inter] using
    measure_eq_sum_preimage_firstEntrySet_inter_add hT hA MeasurableSet.univ n

/-- **Kac's identity for noninvertible maps.** For a measure-preserving map `T` of a finite
measure space and a measurable set `A`, the extended integral of the return time over `A` is the
measure of the set of points whose forward orbit meets `A`. -/
theorem lintegral_positiveReturnTime_eq_measure_iUnion_preimage [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∫⁻ x in A, (positiveReturnTime T A x : ℝ≥0∞) ∂μ = μ (⋃ n, T^[n] ⁻¹' A) := by
  have hG (n : ℕ) : MeasurableSet (firstEntrySet T A univ n) :=
    measurableSet_firstEntrySet hT.measurable hA MeasurableSet.univ n
  have hanti : Antitone (firstEntrySet T A univ) := antitone_nat_of_succ_le fun n x hx ↦ by
    rw [mem_firstEntrySet_iff] at hx ⊢
    exact ⟨fun i hi ↦ hx.1 i (by omega), mem_univ _⟩
  have hlim : Tendsto (fun n ↦ μ (firstEntrySet T A univ n)) atTop
      (𝓝 (μ (⋃ n, T^[n] ⁻¹' A)ᶜ)) := by
    rw [← iInter_firstEntrySet_univ]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hG n).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  have hsum := (ENNReal.tendsto_nat_tsum
    fun k ↦ μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A)).add hlim
  have hU : MeasurableSet (⋃ n, T^[n] ⁻¹' A) :=
    MeasurableSet.iUnion fun n ↦ hT.measurable.iterate n hA
  have h := tendsto_nhds_unique (tendsto_const_nhds.congr
    (measure_univ_eq_sum_add_firstEntrySet hT hA)) hsum
  rw [← measure_add_measure_compl hU] at h
  rw [lintegral_positiveReturnTime_eq_tsum hT.measurable hA]
  exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 h.symm

/-- **Kac's formula for noninvertible maps.** For an ergodic map `T` of a finite measure space
and a measurable set `A` with `μ A ≠ 0`, the extended integral of the return time over `A` is
`μ univ`. -/
theorem lintegral_positiveReturnTime_eq_measure_univ [IsFiniteMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    ∫⁻ x in A, (positiveReturnTime T A x : ℝ≥0∞) ∂μ = μ univ := by
  rw [lintegral_positiveReturnTime_eq_measure_iUnion_preimage hT.toMeasurePreserving hA,
    hT.measure_iUnion_preimage_iterate_eq_measure_univ hA hμA]

/-- **Kac's formula for noninvertible maps.** For an ergodic map `T` of a probability space and
a measurable set `A` with `μ A ≠ 0`, `∫⁻ x in A, positiveReturnTime T A x ∂μ = 1`. -/
theorem lintegral_positiveReturnTime_eq_one [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : μ A ≠ 0) :
    ∫⁻ x in A, (positiveReturnTime T A x : ℝ≥0∞) ∂μ = 1 := by
  rw [lintegral_positiveReturnTime_eq_measure_univ hT hA hμA, measure_univ]

/-- **Kac's lemma for noninvertible maps.** Let `T` be an ergodic map of a probability space,
not necessarily invertible, and `A` a measurable set of positive measure. Then the positive
return time to `A` is finite almost everywhere on `A`, its value is integrable on `A`, and its
integral over `A` is `1`. -/
theorem kac_return_time_integral [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hA : MeasurableSet A) (hμA : 0 < μ A) :
    (∀ᵐ x ∂μ.restrict A, positiveReturnTime T A x ≠ ⊤) ∧
      Integrable (fun x ↦ ((positiveReturnTime T A x).toNat : ℝ)) (μ.restrict A) ∧
        ∫ x in A, ((positiveReturnTime T A x).toNat : ℝ) ∂μ = 1 := by
  have hint := lintegral_positiveReturnTime_eq_one hT hA hμA.ne'
  have hm : Measurable fun x ↦ (positiveReturnTime T A x : ℝ≥0∞) :=
    (measurable_of_countable _).comp (measurable_positiveReturnTime hT.measurable hA)
  have hfin : ∀ᵐ x ∂μ.restrict A, (positiveReturnTime T A x : ℝ≥0∞) < ∞ :=
    ae_lt_top hm (by simp [hint])
  simp_rw [← ENat.toReal_toENNReal]
  refine ⟨hfin.mono fun x hx ↦ by simpa using hx.ne, integrable_toReal_of_lintegral_ne_top
    hm.aemeasurable (by simp [hint]), ?_⟩
  rw [integral_toReal hm.aemeasurable hfin, hint, ENNReal.toReal_one]

end TauCeti
