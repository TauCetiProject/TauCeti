/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# Limits of measure-preserving maps

Let `f i` be maps that preserve measures, from `μ` to an outer regular measure `ν`, and let `f i`
converge to `f` almost everywhere. By Fatou's lemma `μ.map f ≤ ν`
(`TauCeti.map_le_of_tendsto_measurePreserving`). The inequality can be strict when `μ` is infinite,
since mass can escape to infinity: on `ℕ` with the counting measure, the cyclic permutations
`0 → 1 → ⋯ → n → 0` converge to the successor function, whose image misses `0`.
If maps in the other direction converge to an almost everywhere right inverse of `f`, no mass is
lost, and the limit preserves the measure (`TauCeti.measurePreserving_of_tendsto_of_rightInverse`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace β]
  {μ : Measure α} {ν : Measure β} {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]

/-- **Limits of measure-preserving maps do not increase the measure.** If the maps `f i` preserve
the measures `μ` and `ν`, where `ν` is outer regular, and converge almost everywhere to an almost
everywhere measurable `f₀`, then `μ.map f₀ ≤ ν`. -/
theorem map_le_of_tendsto_measurePreserving [OpensMeasurableSpace β] [ν.OuterRegular]
    {f : ι → α → β} {f₀ : α → β} (hf : ∀ᶠ i in l, MeasurePreserving (f i) μ ν)
    (hf₀ : AEMeasurable f₀ μ) (h : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x))) :
    μ.map f₀ ≤ ν := by
  have hopen {u : Set β} (hu : IsOpen u) : μ.map f₀ u ≤ ν u := by
    classical
    -- A point that `f₀` maps into the open set `u` is mapped into `u` by almost all `f i`.
    let φ : ι → α → ℝ≥0∞ := fun i ↦
      if MeasurePreserving (f i) μ ν then (f i ⁻¹' u).indicator 1 else 0
    have hφ (i : ι) : Measurable (φ i) := by
      simp only [φ]
      split_ifs with hi
      exacts [measurable_one.indicator (hi.measurable hu.measurableSet), measurable_zero]
    calc μ.map f₀ u = ∫⁻ x, u.indicator 1 (f₀ x) ∂μ := by
          rw [← lintegral_map' (measurable_one.indicator hu.measurableSet).aemeasurable hf₀,
            lintegral_indicator_one hu.measurableSet]
      _ ≤ ∫⁻ x, liminf (fun i ↦ φ i x) l ∂μ := lintegral_mono_ae <| h.mono fun x hx ↦ by
          by_cases hxu : f₀ x ∈ u
          · refine le_liminf_of_le (by isBoundedDefault) ?_
            filter_upwards [hf, hx.eventually (hu.mem_nhds hxu)] with i hi hiu
            have hiu' : x ∈ f i ⁻¹' u := hiu
            simp [φ, hi, hiu', hxu]
          · simp [hxu]
      _ ≤ liminf (fun i ↦ ∫⁻ x, φ i x ∂μ) l := lintegral_liminf_le hφ
      _ = liminf (fun _ ↦ ν u) l := liminf_congr <| hf.mono fun i hi ↦ by
          simp only [φ, hi, ↓reduceIte]
          rw [lintegral_indicator_one (hi.measurable hu.measurableSet),
            hi.measure_preimage hu.nullMeasurableSet]
      _ = ν u := liminf_const _
  refine Measure.le_iff.2 fun s _ ↦ ?_
  rw [s.measure_eq_iInf_isOpen ν]
  exact le_iInf₂ fun u hsu ↦ le_iInf fun hu ↦ (measure_mono hsu).trans (hopen hu)

/-- **Limits of measure-preserving maps with convergent inverses preserve the measure.** Let the
maps `f i` and `g i` preserve the measures `μ` and `ν`, in the two directions, and converge almost
everywhere to `f₀` and `g₀`. If `f₀` is measurable, `g₀` is almost everywhere measurable and
`f₀ ∘ g₀ = id` almost everywhere, then `f₀` preserves the measures. -/
theorem measurePreserving_of_tendsto_of_rightInverse [TopologicalSpace α] [OpensMeasurableSpace α]
    [OpensMeasurableSpace β] [μ.OuterRegular] [ν.OuterRegular]
    {f : ι → α → β} {f₀ : α → β} {g : ι → β → α} {g₀ : β → α}
    (hf : ∀ᶠ i in l, MeasurePreserving (f i) μ ν) (hg : ∀ᶠ i in l, MeasurePreserving (g i) ν μ)
    (hf₀ : Measurable f₀) (hg₀ : AEMeasurable g₀ ν) (hfg : f₀ ∘ g₀ =ᵐ[ν] id)
    (hfl : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 (f₀ x)))
    (hgl : ∀ᵐ y ∂ν, Tendsto (fun i ↦ g i y) l (𝓝 (g₀ y))) : MeasurePreserving f₀ μ ν := by
  refine ⟨hf₀, (map_le_of_tendsto_measurePreserving hf hf₀.aemeasurable hfl).antisymm ?_⟩
  calc ν = (ν.map g₀).map f₀ := by
        rw [AEMeasurable.map_map_of_aemeasurable hf₀.aemeasurable hg₀,
          Measure.map_congr hfg, Measure.map_id]
    _ ≤ μ.map f₀ := Measure.map_mono (map_le_of_tendsto_measurePreserving hg hg₀ hgl) hf₀

end TauCeti
