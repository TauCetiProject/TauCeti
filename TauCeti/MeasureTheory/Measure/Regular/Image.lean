/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# The measure of the image of a compact set under a continuous family of maps

Let `f θ : X → Y` be a family of maps such that `f θ x` is jointly continuous in `θ` and `x`, and
let `μ` be an outer regular measure on `Y`. For a compact set `K ⊆ X`, every open neighbourhood of
`f θ '' K` contains `f θ' '' K` for `θ'` close to `θ`, so `θ ↦ μ (f θ '' K)` is upper semicontinuous
(`IsCompact.upperSemicontinuous_measure_image`).

For a σ-compact set `A` the image `f θ '' A` is the increasing union of the images of compact sets,
so `θ ↦ μ (f θ '' A)` is measurable (`IsSigmaCompact.measurable_measure_image`). This makes sense of
averages over `θ` of the measure of `f θ '' A`, such as the Favard length of a plane set, the
integral over the directions of the lengths of its projections.
-/

public section

open MeasureTheory Set Function
open scoped Topology

variable {Θ X Y : Type*} [TopologicalSpace Θ] [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace Y] {f : Θ → X → Y}

/-- The measure of the image of a compact set under a jointly continuous family of maps `f θ` is an
upper semicontinuous function of the parameter `θ`, for an outer regular measure. -/
theorem IsCompact.upperSemicontinuous_measure_image {K : Set X} (hK : IsCompact K)
    (hf : Continuous (uncurry f)) (μ : Measure Y) [μ.OuterRegular] :
    UpperSemicontinuous fun θ => μ (f θ '' K) := by
  intro θ y hy
  obtain ⟨U, hKU, hU, hUy⟩ := (f θ '' K).exists_isOpen_lt_of_lt y hy
  have h : ∀ᶠ θ' in 𝓝 θ, ∀ x ∈ K, f θ' x ∈ U :=
    hK.eventually_forall_of_forall_eventually fun x hx =>
      hf.continuousAt.eventually (hU.mem_nhds (hKU (mem_image_of_mem _ hx)))
  filter_upwards [h] with θ' hθ'
  exact (measure_mono (image_subset_iff.2 hθ')).trans_lt hUy

/-- The measure of the image of a σ-compact set under a jointly continuous family of maps `f θ` is a
measurable function of the parameter `θ`, for an outer regular measure. -/
theorem IsSigmaCompact.measurable_measure_image [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {A : Set X} (hA : IsSigmaCompact A) (hf : Continuous (uncurry f)) (μ : Measure Y)
    [μ.OuterRegular] : Measurable fun θ => μ (f θ '' A) := by
  obtain ⟨K, hK, rfl⟩ := hA
  have h (θ : Θ) : μ (f θ '' ⋃ n, K n) = ⨆ n, μ (f θ '' accumulate K n) := by
    rw [← iUnion_accumulate, image_iUnion]
    exact Monotone.measure_iUnion fun m n hmn => image_mono (monotone_accumulate hmn)
  simp_rw [h]
  exact .iSup fun n =>
    ((isCompact_accumulate hK n).upperSemicontinuous_measure_image hf μ).measurable
