/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrals over growing time windows are càdlàg

For a measure `μ` on `ℝ≥0 × E`, a measurable set `B ⊆ E` and a function `g` integrable on every
window `(0, t] × B`, the function `t ↦ ∫_{(0,t] × B} g dμ` is càdlàg, with left limit
`∫_{(0,t) × B} g dμ` at `t` (`MeasureTheory.isCadlag_setIntegral_Ioc_prod`). Both limits come
from dominated convergence. Applied to a random measure, this makes the paths of a sum of marks
of its points over `(0, t]` càdlàg.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace MeasureTheory

/-- If `p` eventually lies in `S u` exactly when it lies in `S₀`, the indicators of `S u` at `p`
tend to that of `S₀`. -/
private theorem tendsto_indicator_apply_of_eventually_mem_iff {ι α F : Type*} [Zero F]
    [TopologicalSpace F] {l : Filter ι}
    {S : ι → Set α} {S₀ : Set α} {g : α → F} {p : α} (h : ∀ᶠ u in l, (p ∈ S u ↔ p ∈ S₀)) :
    Tendsto (fun u ↦ (S u).indicator g p) l (𝓝 (S₀.indicator g p)) :=
  tendsto_const_nhds.congr' (h.mono fun u hu ↦ by
    by_cases hp : p ∈ S₀
    · simp only [indicator_of_mem hp, indicator_of_mem (hu.2 hp)]
    · simp only [indicator_of_notMem hp, indicator_of_notMem (mt hu.1 hp)])

variable {E F : Type*} [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Integrals over growing time windows are càdlàg.** For a measure `μ` on `ℝ≥0 × E` and a
function `g` integrable on every `(0, t] × B`, the function `t ↦ ∫_{(0,t] × B} g dμ` is càdlàg;
its left limit at `t` is `∫_{(0,t) × B} g dμ`. -/
theorem isCadlag_setIntegral_Ioc_prod {μ : Measure (ℝ≥0 × E)} {g : ℝ≥0 × E → F} {B : Set E}
    (hB : MeasurableSet B) (hg : ∀ t, IntegrableOn g (Ioc 0 t ×ˢ B) μ) :
    IsCadlag fun t ↦ ∫ p in Ioc 0 t ×ˢ B, g p ∂μ := by
  have hm (t : ℝ≥0) : MeasurableSet (Ioc 0 t ×ˢ B) := measurableSet_Ioc.prod hB
  have hint (t : ℝ≥0) : Integrable ((Ioc 0 t ×ˢ B).indicator g) μ :=
    (hg t).integrable_indicator (hm t)
  simp_rw [← integral_indicator (hm _)]
  refine ⟨fun t ↦ ?_, fun t ↦ ⟨∫ p, (Ioo 0 t ×ˢ B).indicator g p ∂μ, ?_⟩⟩
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun p ↦ ‖(Ioc 0 (t + 1) ×ˢ B).indicator g p‖)
      (.of_forall fun u ↦ (hint u).aestronglyMeasurable) ?_ (hint (t + 1)).norm
      (.of_forall fun p ↦ tendsto_indicator_apply_of_eventually_mem_iff ?_)
    · filter_upwards [Ioo_mem_nhdsGT (lt_add_one t)] with u hu
      exact .of_forall fun p ↦ norm_indicator_le_of_subset
        (prod_mono (Ioc_subset_Ioc_right hu.2.le) subset_rfl) g p
    · rcases le_or_gt p.1 t with h | h
      · filter_upwards [self_mem_nhdsWithin] with u (hu : t < u)
        simp only [mem_prod, mem_Ioc]
        exact ⟨fun h' ↦ ⟨⟨h'.1.1, h⟩, h'.2⟩, fun h' ↦ ⟨⟨h'.1.1, h.trans hu.le⟩, h'.2⟩⟩
      · filter_upwards [Ioo_mem_nhdsGT h] with u hu
        simp only [mem_prod, mem_Ioc]
        exact ⟨fun h' ↦ absurd h'.1.2 (not_le.2 hu.2), fun h' ↦ absurd h'.1.2 (not_le.2 h)⟩
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun p ↦ ‖(Ioc 0 t ×ˢ B).indicator g p‖)
      (.of_forall fun u ↦ (hint u).aestronglyMeasurable) ?_ (hint t).norm
      (.of_forall fun p ↦ tendsto_indicator_apply_of_eventually_mem_iff ?_)
    · filter_upwards [self_mem_nhdsWithin] with u (hu : u < t)
      exact .of_forall fun p ↦ norm_indicator_le_of_subset
        (prod_mono (Ioc_subset_Ioc_right hu.le) subset_rfl) g p
    · rcases lt_or_ge p.1 t with h | h
      · filter_upwards [Ioo_mem_nhdsLT h] with u hu
        simp only [mem_prod, mem_Ioc, mem_Ioo]
        exact ⟨fun h' ↦ ⟨⟨h'.1.1, h⟩, h'.2⟩, fun h' ↦ ⟨⟨h'.1.1, hu.1.le⟩, h'.2⟩⟩
      · filter_upwards [self_mem_nhdsWithin] with u (hu : u < t)
        simp only [mem_prod, mem_Ioc, mem_Ioo]
        exact ⟨fun h' ↦ absurd (h'.1.2.trans_lt hu) (not_lt.2 h),
          fun h' ↦ absurd h'.1.2 (not_lt.2 h)⟩

end MeasureTheory
