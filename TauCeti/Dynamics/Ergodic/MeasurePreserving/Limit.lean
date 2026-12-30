/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Limits of measure-preserving maps

Let the maps `f i` converge to `f₀` almost everywhere for `μ`, along a nontrivial countably
generated filter, for instance as a sequence, and let `ν` be an outer regular measure. If
`μ (f i ⁻¹' u) ≤ ν u` holds eventually for every open set `u`, then `μ (f₀ ⁻¹' s) ≤ ν s` for every
set `s`, where neither `s` nor any of the maps need be measurable
(`MeasureTheory.measure_preimage_le_of_tendsto`). In particular `f₀` pulls null sets back to null
sets.

If the `f i` are almost everywhere measurable with `μ.map (f i) ≤ ν`, for instance if they preserve
the measures, and `f₀` is almost everywhere measurable, then `μ.map f₀ ≤ ν`
(`Filter.Eventually.map_le_of_tendsto`). The inequality can be strict for measure-preserving `f i`
when `μ` is infinite, since mass can escape to infinity: on `ℕ` with the counting measure, the
cyclic permutations `0 → 1 → ⋯ → n → 0` converge to the successor function, whose image misses `0`.
If `f₀` is measurable, `μ` is outer regular too, and maps in the other direction with the
corresponding properties converge to an almost everywhere right inverse of `f₀`, then no mass is
lost, and `f₀` preserves the measures
(`Filter.Eventually.measurePreserving_of_tendsto_of_ae_comp_eq_id`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace β]
  {μ : Measure α} {ν : Measure β} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]

/-- **Limits of maps that do not increase the measure do not increase it.** Let the maps `f i`
converge to `f₀` almost everywhere along a nontrivial countably generated filter, and let
`μ (f i ⁻¹' u) ≤ ν u` hold eventually for every open set `u`, where `ν` is outer regular. Then
`μ (f₀ ⁻¹' s) ≤ ν s` for every set `s`. Neither `s` nor the maps need be measurable. -/
theorem MeasureTheory.measure_preimage_le_of_tendsto [ν.OuterRegular] {f : ι → α → β} {f₀ : α → β}
    (hf : ∀ u, IsOpen u → ∀ᶠ i in l, μ (f i ⁻¹' u) ≤ ν u)
    (h : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x))) (s : Set β) : μ (f₀ ⁻¹' s) ≤ ν s := by
  rw [s.measure_eq_iInf_isOpen ν]
  refine le_iInf₂ fun u hsu ↦ le_iInf fun hu ↦ (measure_mono (preimage_mono hsu)).trans ?_
  obtain ⟨i, hi⟩ := l.exists_seq_tendsto
  -- A point that `f₀` maps into the open set `u` is mapped into `u` by almost all `f (i n)`.
  let B (n : ℕ) : Set α := ⋂ m ≥ n, f (i m) ⁻¹' u
  have hB : Monotone B := fun _ _ hnk ↦ iInter₂_mono' fun m hm ↦
    ⟨m, hnk.trans hm, Subset.rfl⟩
  have hsub : ∀ᵐ x ∂μ, x ∈ f₀ ⁻¹' u → x ∈ ⋃ n, B n := h.mono fun x hx hxu ↦ by
    obtain ⟨n, hn⟩ := eventually_atTop.1 ((hx.comp hi).eventually (hu.mem_nhds hxu))
    exact mem_iUnion.2 ⟨n, mem_iInter₂.2 hn⟩
  refine (measure_mono_ae hsub).trans (hB.measure_iUnion.trans_le (iSup_le fun n ↦ ?_))
  obtain ⟨m, hm, hnm⟩ := ((hi.eventually (hf u hu)).and (eventually_ge_atTop n)).exists
  exact (measure_mono (iInter₂_subset m hnm)).trans hm

namespace Filter.Eventually

/-- **Limits of maps that do not increase the measure do not increase it**, for pushforwards: let
the almost everywhere measurable maps `f i` with `μ.map (f i) ≤ ν`, where `ν` is outer regular,
converge almost everywhere along a nontrivial countably generated filter to an almost everywhere
measurable `f₀`. Then `μ.map f₀ ≤ ν`. -/
theorem map_le_of_tendsto [ν.OuterRegular] {f : ι → α → β} {f₀ : α → β}
    (hf : ∀ᶠ i in l, AEMeasurable (f i) μ) (hle : ∀ᶠ i in l, μ.map (f i) ≤ ν)
    (hf₀ : AEMeasurable f₀ μ) (h : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x))) :
    μ.map f₀ ≤ ν :=
  Measure.le_iff.2 fun s hs ↦ by
    rw [Measure.map_apply_of_aemeasurable hf₀ hs]
    refine measure_preimage_le_of_tendsto (fun u _ ↦ ?_) h s
    filter_upwards [hf, hle] with i hi hi'
    exact (Measure.le_map_apply hi u).trans (hi' u)

/-- **Limits of measure-preserving maps with convergent inverses preserve the measure.** Let the
almost everywhere measurable maps `f i` and `g i` satisfy `μ.map (f i) ≤ ν` and `ν.map (g i) ≤ μ`
for outer regular measures `μ` and `ν`, for instance because they preserve the measures, and let
them converge almost everywhere to `f₀` and `g₀` along a nontrivial countably generated filter. If
`f₀` is measurable and `f₀ ∘ g₀ = id` almost everywhere, then `f₀` preserves the measures. -/
theorem measurePreserving_of_tendsto_of_ae_comp_eq_id [TopologicalSpace α]
    [μ.OuterRegular] [ν.OuterRegular] {f : ι → α → β} {f₀ : α → β} {g : ι → β → α} {g₀ : β → α}
    (hf : ∀ᶠ i in l, AEMeasurable (f i) μ) (hfle : ∀ᶠ i in l, μ.map (f i) ≤ ν)
    (hg : ∀ᶠ i in l, AEMeasurable (g i) ν) (hgle : ∀ᶠ i in l, ν.map (g i) ≤ μ)
    (hf₀ : Measurable f₀) (hfl : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x)))
    (hgl : ∀ᵐ y ∂ν, Tendsto (fun i ↦ g i y) l (𝓝 (g₀ y))) (hfg : f₀ ∘ g₀ =ᵐ[ν] id) :
    MeasurePreserving f₀ μ ν := by
  refine ⟨hf₀, (hf.map_le_of_tendsto hfle hf₀.aemeasurable hfl).antisymm <|
    Measure.le_iff.2 fun s hs ↦ ?_⟩
  rw [Measure.map_apply hf₀ hs]
  calc ν s = ν (g₀ ⁻¹' (f₀ ⁻¹' s)) := measure_congr (hfg.symm.preimage s)
    _ ≤ μ (f₀ ⁻¹' s) := measure_preimage_le_of_tendsto (fun u _ ↦ by
      filter_upwards [hg, hgle] with i hi hi'
      exact (Measure.le_map_apply hi u).trans (hi' u)) hgl _

end Filter.Eventually
