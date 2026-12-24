/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Comap
public import TauCeti.MeasureTheory.MeasurableSpace.Sigma

/-!
# Measures on countable dependent sums

A measure on a countable dependent sum `Σ i, X i` is the sum of the pushforwards of its
restrictions to the summands (`TauCeti.sum_map_sigmaMk_comap`), where the restriction of `ν` to the
summand `X i` is `ν.comap (Sigma.mk i)`. The restrictions of `∑ i, (μ i).map (Sigma.mk i)` are the
`μ i` (`TauCeti.comap_sigmaMk_sum_map`). So a map that acts summand by summand is measure
preserving exactly when each of its components is (`TauCeti.measurePreserving_sigmaMap_iff`).

## Main results

* `TauCeti.comap_sigmaMk_sum_map`, `TauCeti.sum_map_sigmaMk_comap`: a family of measures on the
  summands corresponds to a measure on the sum.
* `TauCeti.measurePreserving_sigmaMap_iff`: `Sigma.map id f` preserves measures exactly when every
  `f i` preserves their restrictions.
-/

public section

open MeasureTheory Set Function

namespace TauCeti

variable {ι : Type*} {X Y : ι → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]

/-- The restriction to the summand `X j` of the sum of the measures `μ i` on the summands of
`Σ i, X i` is `μ j`. -/
@[simp]
theorem comap_sigmaMk_sum_map (μ : ∀ i, Measure (X i)) (j : ι) :
    (Measure.sum fun i ↦ (μ i).map (Sigma.mk i)).comap (Sigma.mk j) = μ j := by
  ext s hs
  have he := measurableEmbedding_sigmaMk (X := X)
  rw [(he j).comap_apply, Measure.sum_apply _ ((he j).measurableSet_image.2 hs), tsum_eq_single j]
  · rw [(he j).map_apply, sigma_mk_preimage_image_eq_self]
  · intro i hi
    rw [(he i).map_apply, sigma_mk_preimage_image' hi.symm, measure_empty]

variable [Countable ι]

/-- A measure on a countable dependent sum is the sum of the pushforwards of its restrictions to
the summands. -/
theorem sum_map_sigmaMk_comap (ν : Measure (Σ i, X i)) :
    (Measure.sum fun i ↦ (ν.comap (Sigma.mk i)).map (Sigma.mk i)) = ν := by
  simp_rw [(measurableEmbedding_sigmaMk _).map_comap]
  have hdisj : Pairwise (Disjoint on fun i ↦ range (Sigma.mk i : X i → Σ i, X i)) :=
    fun i j hij ↦ disjoint_iff_inter_eq_empty.2 <| by
      ext ⟨k, x⟩
      simp only [range_sigmaMk, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl
      exact hij
  rw [← Measure.restrict_iUnion hdisj fun i ↦ (measurableEmbedding_sigmaMk i).measurableSet_range,
    show ⋃ i, range (Sigma.mk i : X i → Σ i, X i) = univ from
      eq_univ_of_forall fun ⟨i, x⟩ ↦ mem_iUnion.2 ⟨i, x, rfl⟩, Measure.restrict_univ]

/-- A map of countable dependent sums that acts summand by summand is measure preserving exactly
when each of its components preserves the restrictions of the measures to the summands. -/
theorem measurePreserving_sigmaMap_iff {f : ∀ i, X i → Y i} {ν : Measure (Σ i, X i)}
    {ν' : Measure (Σ i, Y i)} :
    MeasurePreserving (Sigma.map id f) ν ν' ↔
      ∀ i, MeasurePreserving (f i) (ν.comap (Sigma.mk i)) (ν'.comap (Sigma.mk i)) := by
  have hcomp (i : ι) : Sigma.map id f ∘ Sigma.mk i = Sigma.mk i ∘ f i := rfl
  have hmeas (hf : ∀ i, Measurable (f i)) : Measurable (Sigma.map id f) :=
    measurable_sigma_iff.2 fun i ↦ (measurable_sigmaMk i).comp (hf i)
  have hmap (hf : ∀ i, Measurable (f i)) : ν.map (Sigma.map id f) =
      Measure.sum fun i ↦ ((ν.comap (Sigma.mk i)).map (f i)).map (Sigma.mk i) := by
    conv_lhs => rw [← sum_map_sigmaMk_comap ν]
    rw [Measure.map_sum (hmeas hf).aemeasurable]
    refine congrArg Measure.sum (funext fun i ↦ ?_)
    rw [Measure.map_map (hmeas hf) (measurable_sigmaMk i), hcomp,
      Measure.map_map (measurable_sigmaMk i) (hf i)]
  refine ⟨fun h i ↦ ?_, fun h ↦ ⟨hmeas fun i ↦ (h i).measurable, ?_⟩⟩
  · have hf (j : ι) : Measurable (f j) := (measurableEmbedding_sigmaMk j).measurable_comp_iff.1
      (hcomp j ▸ h.measurable.comp (measurable_sigmaMk j))
    refine ⟨hf i, ?_⟩
    rw [← h.map_eq, hmap hf, comap_sigmaMk_sum_map]
  · rw [hmap fun i ↦ (h i).measurable]
    simp_rw [fun i ↦ (h i).map_eq]
    exact sum_map_sigmaMk_comap ν'

end TauCeti
