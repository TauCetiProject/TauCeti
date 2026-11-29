/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.InducedMap

/-!
# Ergodicity of induced maps

For an ergodic map `T` of a finite measure space, not necessarily invertible, and a measurable
set `A`, the induced map `TauCeti.inducedMap T A` is ergodic for the restriction `μ.restrict A`
(`TauCeti.ergodic_inducedMap`) and for the normalized restriction `(μ A)⁻¹ • μ.restrict A`
(`TauCeti.ergodic_inducedMap_smul`).

Every visit of an orbit to `A` is a visit of the induced orbit: if `T^[n] x ∈ A` then
`T^[n] x = (inducedMap T A)^[k] x` for some `k` (`TauCeti.exists_iterate_inducedMap_eq`). So
for a set `s` with `inducedMap T A ⁻¹' s = s`, a point of `A \ s` never visits `s ∩ A`, while
every point of `s ∩ A` lies in the forward saturation `⋃ n, T^[n] ⁻¹' (s ∩ A)`. That saturation
satisfies `T⁻¹ C ⊆ C`, so by ergodicity of `T` it is null or conull, and accordingly `s ∩ A` or
`A \ s` is null.

## Main results

* `TauCeti.exists_iterate_inducedMap_eq`: visits to `A` are iterates of the induced map.
* `TauCeti.ergodic_inducedMap`, `TauCeti.ergodic_inducedMap_smul`.

## References

* O. Sarig, *Lecture Notes on Ergodic Theory* (author notes dated 3 April 2023), Theorem 1.7,
  p. 28.
-/

public section

open MeasureTheory Set Filter

namespace TauCeti

variable {X : Type*} {T : X → X} {A : Set X}

/-- **Visits to `A` are induced iterates.** If the orbit of `x` is in `A` at time `n`, then
`T^[n] x` is an iterate of `x` under the induced map. -/
theorem exists_iterate_inducedMap_eq {n : ℕ} {x : X} (hx : T^[n] x ∈ A) :
    ∃ k, (inducedMap T A)^[k] x = T^[n] x := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, rfl⟩
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1
      (positiveReturnTime_ne_top_iff.2 ⟨n, hn, hx⟩)
    have hmn : (m : ℕ∞) ≤ n := hm ▸ positiveReturnTime_le_of_mem hn hx
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact positiveReturnTime_ne_zero T A x (by simpa using hm.symm)
    have hmn' : m ≤ n := by exact_mod_cast hmn
    have hT : T^[n] x = T^[n - m] (inducedMap T A x) := by
      rw [inducedMap_eq_iterate_of_positiveReturnTime_eq hm.symm, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hmn']
    obtain ⟨k, hk⟩ := ih (n - m) (by omega) (hT ▸ hx)
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk, hT]⟩

/-- If `inducedMap T A ⁻¹' s = s` and `x ∉ s`, then the orbit of `x` never visits `s ∩ A`. -/
theorem iterate_notMem_inter_of_preimage_inducedMap_eq {s : Set X}
    (hs : inducedMap T A ⁻¹' s = s) {x : X} (hx : x ∉ s) (n : ℕ) : T^[n] x ∉ s ∩ A := by
  have hk' (k : ℕ) : (inducedMap T A)^[k] x ∉ s := by
    induction k with
    | zero => exact hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have h' : (inducedMap T A)^[k] x ∈ inducedMap T A ⁻¹' s := h
      exact ih (hs ▸ h')
  rintro ⟨hns, hnA⟩
  obtain ⟨k, hk⟩ := exists_iterate_inducedMap_eq hnA
  exact hk' k (hk ▸ hns)

variable [MeasurableSpace X] {μ : Measure X}

/-- **Ergodicity of the induced map.** For an ergodic map `T` of a finite measure space and a
measurable set `A`, the induced map is ergodic for `μ.restrict A`. -/
theorem ergodic_inducedMap [IsFiniteMeasure μ] (hT : Ergodic T μ) (hA : MeasurableSet A) :
    Ergodic (inducedMap T A) (μ.restrict A) := by
  refine Ergodic.of_preimage_eq (measurePreserving_inducedMap hT.toMeasurePreserving hA)
    fun s hs hinv ↦ ?_
  set C : Set X := ⋃ n, T^[n] ⁻¹' (s ∩ A)
  have hC : MeasurableSet C := MeasurableSet.iUnion fun n ↦ hT.measurable.iterate n (hs.inter hA)
  have hsub : T ⁻¹' C ⊆ C := fun x hx ↦ by
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨n + 1, by rwa [mem_preimage, Function.iterate_succ_apply]⟩
  rw [eventuallyEmptyOrUniv_iff, ae_restrict_iff' hA, ae_restrict_iff' hA]
  rcases hT.ae_empty_or_univ_of_preimage_ae_le hC.nullMeasurableSet
    (LE.le.eventuallySubset hsub) with h | h
  · right
    have h0 : μ (s ∩ A) = 0 :=
      measure_mono_null (fun x hx ↦ mem_iUnion.2 ⟨0, hx⟩) (by rw [measure_congr h, measure_empty])
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx hxA hxs
    exact hx ⟨hxs, hxA⟩
  · left
    filter_upwards [ae_iff.2 (ae_eq_univ.1 h)] with x hx _
    by_contra hxs
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact iterate_notMem_inter_of_preimage_inducedMap_eq hinv hxs n hn

/-- **Ergodicity of the induced map** for the normalized restriction `(μ A)⁻¹ • μ.restrict A`. -/
theorem ergodic_inducedMap_smul [IsFiniteMeasure μ] (hT : Ergodic T μ) (hA : MeasurableSet A) :
    Ergodic (inducedMap T A) ((μ A)⁻¹ • μ.restrict A) :=
  (ergodic_inducedMap hT hA).smul_measure _

end TauCeti
