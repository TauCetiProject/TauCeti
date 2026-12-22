/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import TauCeti.Dynamics.Ergodic.InducedMap
import Mathlib.MeasureTheory.Measure.WithDensity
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
`⋃ n, T^[n] ⁻¹' A` (`TauCeti.tendsto_measure_firstEntrySet_univ`), and the layer-cake formula
`TauCeti.lintegral_positiveReturnTime_eq_tsum` finishes the proof.

Telescoping `μ (E \ A)` in the same way, for `A` whose forward saturation has full measure, gives
the level decomposition
`μ E = ∑' k, μ ({x | k < positiveReturnTime T A x} ∩ A ∩ T^[k] ⁻¹' E)`
(`TauCeti.measure_eq_tsum_lt_positiveReturnTime_inter_preimage`), which for `E = univ` is the
`n → ∞` limit of the identity above, that is `∫⁻ x in A, positiveReturnTime T A x ∂μ = μ univ`.

## Main results

* `Ergodic.measure_iUnion_preimage_iterate_eq_measure_univ`: for ergodic `T` and `μ A ≠ 0`, the
  forward saturation `⋃ n, T^[n] ⁻¹' A` is conull.
* `TauCeti.measure_univ_eq_sum_add_firstEntrySet`: the telescoped identity above, the case
  `B = univ` of `TauCeti.measure_eq_sum_preimage_firstEntrySet_inter_add`.
* `TauCeti.lintegral_positiveReturnTime_eq_measure_iUnion_preimage`.
* `TauCeti.measure_eq_tsum_lt_positiveReturnTime_inter_preimage`: the level decomposition.
* `TauCeti.lintegral_eq_tsum_lt_positiveReturnTime`: integration over the excursions from `A`.
* `TauCeti.lintegral_mul_positiveReturnTime_of_invariant`: Kac's formula with an invariant density,
  `∫⁻ x in A, f x * positiveReturnTime T A x ∂μ = ∫⁻ x, f x ∂μ` for `f ∘ T = f`.
* `TauCeti.lintegral_positiveReturnTime_eq_measure_univ`,
  `TauCeti.lintegral_positiveReturnTime_eq_one`, `TauCeti.kac_return_time_integral`.
* `TauCeti.lintegral_cond_mul_toNat_positiveReturnTime_of_invariant`,
  `TauCeti.lintegral_cond_toNat_positiveReturnTime`,
  `TauCeti.integrable_cond_toNat_positiveReturnTime`: the same for the natural-number return time
  and the normalized restriction `μ[|A]`, without ergodicity.

## References

* M. Kac, *On the notion of recurrence in discrete stochastic processes*, Bull. Amer. Math. Soc.
  53 (1947), 1002–1010.
* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), the section on
  induced transformations (Theorem 1.7, p. 28) and Kac's formula, which follows it there.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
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

/-- The points `x ∈ A` with `T x, …, T^[k + 1] x ∉ A` and `T^[k + 1] x ∈ E`, that is the points of
`A` whose image `T x` lands in `E \ A` at time `k` without visiting `A` before, are the points of
`A` returning after time `k + 1` whose `(k + 1)`-st iterate lies in `E`. -/
theorem preimage_firstEntrySet_sdiff_inter (E : Set X) (k : ℕ) :
    T ⁻¹' firstEntrySet T A (E \ A) k ∩ A =
      {x | ((k + 1 : ℕ) : ℕ∞) < positiveReturnTime T A x} ∩ A ∩ T^[k + 1] ⁻¹' E := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_firstEntrySet_iff, Set.mem_sdiff, mem_ofPred_eq,
    lt_positiveReturnTime_iff, ← Function.iterate_succ_apply]
  constructor
  · rintro ⟨⟨h, hE, hA'⟩, hx⟩
    refine ⟨⟨fun i hi hik hiA ↦ ?_, hx⟩, hE⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hi.ne'
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_succ_le_succ hik)) with hj | rfl
    · exact h j hj hiA
    · exact hA' hiA
  · rintro ⟨⟨h, hx⟩, hE⟩
    exact ⟨⟨fun i hi ↦ h (i + 1) (by omega) (by omega), hE, h (k + 1) (by omega) le_rfl⟩, hx⟩

variable [MeasurableSpace X] {μ : Measure X}

/-- The measure of the points avoiding `A` at the times `0, …, n - 1` tends to the measure of the
points whose forward orbit never meets `A`. -/
theorem tendsto_measure_firstEntrySet_univ [IsFiniteMeasure μ] (hT : Measurable T)
    (hA : MeasurableSet A) :
    Tendsto (fun n ↦ μ (firstEntrySet T A univ n)) atTop (𝓝 (μ (⋃ n, T^[n] ⁻¹' A)ᶜ)) := by
  have hanti : Antitone (firstEntrySet T A univ) := antitone_nat_of_succ_le fun n x hx ↦ by
    rw [mem_firstEntrySet_iff] at hx ⊢
    exact ⟨fun i hi ↦ hx.1 i (by omega), mem_univ _⟩
  rw [← iInter_firstEntrySet_univ]
  exact tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_firstEntrySet hT hA MeasurableSet.univ n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩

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
  have hsum := (ENNReal.tendsto_nat_tsum
    fun k ↦ μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A)).add
      (tendsto_measure_firstEntrySet_univ (μ := μ) hT.measurable hA)
  have hU : MeasurableSet (⋃ n, T^[n] ⁻¹' A) :=
    MeasurableSet.iUnion fun n ↦ hT.measurable.iterate n hA
  have h := tendsto_nhds_unique (tendsto_const_nhds.congr
    (measure_univ_eq_sum_add_firstEntrySet hT hA)) hsum
  rw [← measure_add_measure_compl hU] at h
  rw [lintegral_positiveReturnTime_eq_tsum hT.measurable hA]
  exact (ENNReal.add_left_inj (measure_ne_top _ _)).1 h.symm

/-- **Level decomposition.** For a measure-preserving map `T` of a finite measure space and a
measurable set `A` whose forward saturation has full measure, every measurable `E` satisfies
`μ E = ∑' k, μ ({x | k < positiveReturnTime T A x} ∩ A ∩ T^[k] ⁻¹' E)`. -/
theorem measure_eq_tsum_lt_positiveReturnTime_inter_preimage [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ)
    {E : Set X} (hE : MeasurableSet E) :
    μ E = ∑' k : ℕ, μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A ∩ T^[k] ⁻¹' E) := by
  set f : ℕ → ℝ≥0∞ := fun k ↦ μ ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A ∩ T^[k] ⁻¹' E)
  have hEA : MeasurableSet (E \ A) := hE.diff hA
  -- the remainders avoid `A` before time `n`, so they shrink to a null set
  have hU : MeasurableSet (⋃ n, T^[n] ⁻¹' A) :=
    MeasurableSet.iUnion fun n ↦ hT.measurable.iterate n hA
  have hlim := tendsto_measure_firstEntrySet_univ (μ := μ) hT.measurable hA
  rw [measure_compl hU (measure_ne_top _ _), hsat, tsub_self] at hlim
  have hrem : Tendsto (fun n ↦ μ (firstEntrySet T A (E \ A) n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ bot_le)
      fun n ↦ measure_mono fun x hx ↦ by
        rw [mem_firstEntrySet_iff] at hx ⊢
        exact ⟨hx.1, mem_univ _⟩
  -- telescoping `μ (E \ A)` along the splitting by `A`
  have htel (n : ℕ) : μ (E \ A) = ∑ k ∈ Finset.range n, f (k + 1) +
      μ (firstEntrySet T A (E \ A) n) := by
    simpa only [preimage_firstEntrySet_sdiff_inter] using
      measure_eq_sum_preimage_firstEntrySet_inter_add hT hA hEA n
  have hsum := (ENNReal.tendsto_nat_tsum fun k ↦ f (k + 1)).add hrem
  rw [add_zero] at hsum
  have hdiff : μ (E \ A) = ∑' k, f (k + 1) :=
    tendsto_nhds_unique (tendsto_const_nhds.congr htel) hsum
  have hf0 : f 0 = μ (E ∩ A) := by
    simp only [f, Nat.cast_zero, Function.iterate_zero, preimage_id_eq, id_eq]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦
      ⟨⟨(zero_lt_one.trans_le (one_le_positiveReturnTime T A x)), h.2⟩, h.1⟩⟩
  rw [← measure_inter_add_sdiff E hA, hdiff, ← hf0]
  exact (tsum_eq_zero_add' CompleteLattice.summable).symm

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

/-- **Integration over the excursions from `A`.** For a measure-preserving map `T` of a finite
measure space and a measurable set `A` whose forward saturation has full measure, the integral of
`f` is the sum over `k` of the integrals of `f ∘ T^[k]` over the points of `A` whose return time
exceeds `k`. -/
theorem lintegral_eq_tsum_lt_positiveReturnTime [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) {f : X → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x, f x ∂μ =
      ∑' k : ℕ, ∫⁻ x in {x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A, f (T^[k] x) ∂μ := by
  have hμ : μ = Measure.sum fun k : ℕ ↦
      (μ.restrict ({x | (k : ℕ∞) < positiveReturnTime T A x} ∩ A)).map T^[k] := by
    ext E hE
    rw [Measure.sum_apply _ hE,
      measure_eq_tsum_lt_positiveReturnTime_inter_preimage hT hA hsat hE]
    refine tsum_congr fun k ↦ ?_
    rw [Measure.map_apply (hT.measurable.iterate k) hE,
      Measure.restrict_apply (hT.measurable.iterate k hE), inter_comm]
  conv_lhs => rw [hμ]
  rw [lintegral_sum_measure]
  exact tsum_congr fun k ↦ lintegral_map hf (hT.measurable.iterate k)

/-- **Kac's formula with an invariant density.** For a measure-preserving map `T` of a finite
measure space, a measurable set `A` whose forward saturation has full measure and a measurable
`T`-invariant `f`, the integral over `A` of `f` times the return time is the integral of `f`. -/
theorem lintegral_mul_positiveReturnTime_of_invariant [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfT : f ∘ T = f) :
    ∫⁻ x in A, f x * (positiveReturnTime T A x : ℝ≥0∞) ∂μ = ∫⁻ x, f x ∂μ := by
  have hiter (k : ℕ) (x : X) : f (T^[k] x) = f x :=
    congrFun (Function.iterate_invariant hfT k) x
  have hr : Measurable fun x ↦ (positiveReturnTime T A x : ℝ≥0∞) :=
    (measurable_of_countable _).comp (measurable_positiveReturnTime hT.measurable hA)
  have hE (k : ℕ) := (measurableSet_lt_positiveReturnTime hT.measurable hA k).inter hA
  have hdens : ∫⁻ x in A, f x * (positiveReturnTime T A x : ℝ≥0∞) ∂μ =
      ∫⁻ x in A, (positiveReturnTime T A x : ℝ≥0∞) ∂μ.withDensity f := by
    rw [restrict_withDensity hA, lintegral_withDensity_eq_lintegral_mul _ hf hr]
    simp only [Pi.mul_apply]
  rw [hdens, lintegral_eq_tsum_lt_positiveReturnTime hT hA hsat hf,
    lintegral_positiveReturnTime_eq_tsum hT.measurable hA]
  refine tsum_congr fun k ↦ ?_
  rw [withDensity_apply _ (hE k)]
  simp only [hiter]

/-! ### Return times as natural numbers, for the normalized restriction -/

/-- The return time to a measurable set, as a natural number (`0` where it is infinite), is
measurable. -/
theorem measurable_toNat_positiveReturnTime (hT : Measurable T) (hA : MeasurableSet A) :
    Measurable fun x ↦ (positiveReturnTime T A x).toNat :=
  (measurable_from_top (f := ENat.toNat)).comp (measurable_positiveReturnTime hT hA)

/-- For a measure-preserving map of a finite measure space, almost every point of `A` returns to
`A` infinitely often, each time after a finite time. -/
theorem ae_forall_positiveReturnTime_iterate_inducedMap_ne_top [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    ∀ᵐ x ∂μ[|A], ∀ j, positiveReturnTime T A ((inducedMap T A)^[j] x) ≠ ⊤ := by
  have h : ∀ᵐ x ∂μ[|A], positiveReturnTime T A x ≠ ⊤ := by
    filter_upwards [ae_cond_mem hA, cond_absolutelyContinuous.ae_le
      (hT.conservative.ae_mem_imp_positiveReturnTime_ne_top hA.nullMeasurableSet)]
      with x hx hx' using hx' hx
  have hU : MeasurePreserving (inducedMap T A) μ[|A] μ[|A] :=
    measurePreserving_inducedMap_smul hT hA
  exact ae_all_iff.2 fun j ↦ (hU.iterate j).quasiMeasurePreserving.ae h

/-- **Kac's formula with an invariant density, for the normalized restriction.** For a
measure-preserving map `T` of a finite measure space, a measurable set `A` whose forward saturation
has full measure and a measurable `T`-invariant `f`, the integral of `f` times the return time
against `μ[|A]` is `(∫⁻ x, f x ∂μ) / μ A`. -/
theorem lintegral_cond_mul_toNat_positiveReturnTime_of_invariant [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hfT : f ∘ T = f) :
    ∫⁻ x, f x * ((positiveReturnTime T A x).toNat : ℝ≥0∞) ∂μ[|A] = (∫⁻ x, f x ∂μ) / μ A := by
  have h : ∫⁻ x, f x * ((positiveReturnTime T A x).toNat : ℝ≥0∞) ∂μ[|A] =
      ∫⁻ x, f x * (positiveReturnTime T A x : ℝ≥0∞) ∂μ[|A] := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_forall_positiveReturnTime_iterate_inducedMap_ne_top hT hA] with x hx
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hx 0)
    simp only [Function.iterate_zero, id_eq] at hn
    simp [← hn]
  rw [h, ProbabilityTheory.cond, lintegral_smul_measure,
    lintegral_mul_positiveReturnTime_of_invariant hT hA hsat hf hfT, smul_eq_mul,
    ENNReal.div_eq_inv_mul]

/-- **Kac's formula for the normalized restriction.** For a measure-preserving map `T` of a finite
measure space and a measurable set `A` whose forward saturation has full measure, the mean return
time for `μ[|A]` is `μ univ / μ A`. -/
theorem lintegral_cond_toNat_positiveReturnTime [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A)
    (hsat : μ (⋃ n, T^[n] ⁻¹' A) = μ univ) :
    ∫⁻ x, ((positiveReturnTime T A x).toNat : ℝ≥0∞) ∂μ[|A] = μ univ / μ A := by
  simpa only [one_mul, lintegral_const] using
    lintegral_cond_mul_toNat_positiveReturnTime_of_invariant hT hA hsat (f := fun _ ↦ 1)
      measurable_const rfl

/-- For a measure-preserving map of a finite measure space, the return time to a measurable set is
integrable for the normalized restriction. -/
theorem integrable_cond_toNat_positiveReturnTime [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) (hA : MeasurableSet A) :
    Integrable (fun x ↦ ((positiveReturnTime T A x).toNat : ℝ)) μ[|A] := by
  rcases eq_or_ne (μ A) 0 with h | h
  · simp [cond_eq_zero_of_meas_eq_zero h]
  have hm : Measurable fun x ↦ (positiveReturnTime T A x : ℝ≥0∞) :=
    (measurable_of_countable _).comp (measurable_positiveReturnTime hT.measurable hA)
  simp_rw [← ENat.toReal_toENNReal]
  refine (integrable_toReal_of_lintegral_ne_top hm.aemeasurable ?_).smul_measure
    (ENNReal.inv_ne_top.2 h)
  rw [lintegral_positiveReturnTime_eq_measure_iUnion_preimage hT hA]
  exact measure_ne_top _ _

end TauCeti
