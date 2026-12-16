/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Tight laws without separability of the ambient space

An almost everywhere strongly measurable map into a complete metric space has a tight law
under any finite measure. The ambient space need not be separable: the closure of the range
of a strongly measurable representative supplies a complete separable carrier.

Uniform tightness of two families of laws on the same measure space also gives uniform
tightness of all pairwise differences. No independence, moment bound, or common exceptional
set over the index families is required. These facts allow tightness arguments for random
series in nonseparable Banach spaces.

The localization and compact-difference arguments follow Hytönen, van Neerven, Veraar and
Weis, *Analysis in Banach Spaces II*, §6.4 (in particular the proof of Theorem 6.4.5).
-/

public section

open MeasureTheory Set TopologicalSpace

namespace MeasureTheory

variable {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y] [CompleteSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → Y}

/-- A strongly measurable map into a complete metric space has a tight law under a finite
measure, even when the ambient target is not separable. -/
theorem StronglyMeasurable.isTightMeasureSet_map (hf : StronglyMeasurable f) :
    IsTightMeasureSet {μ.map f} := by
  let s := closure (range f)
  have hs : IsClosed s := isClosed_closure
  let : CompleteSpace s := hs.completeSpace_coe
  let : SeparableSpace s := hf.isSeparable_range.closure.separableSpace
  let g : Ω → s := fun ω ↦ ⟨f ω, subset_closure (mem_range_self ω)⟩
  have hg : Measurable g := hf.measurable.subtype_mk
  have ht := (isTightMeasureSet_singleton (μ := μ.map g)).map
    (continuous_subtypeVal : Continuous (Subtype.val : s → Y))
  simpa only [image_singleton, Measure.map_map measurable_subtypeVal hg,
    Function.comp_def] using ht

/-- An a.e. strongly measurable map into a complete metric space has a tight law under a
finite measure. No separability assumption on the ambient target is needed. -/
theorem AEStronglyMeasurable.isTightMeasureSet_map (hf : AEStronglyMeasurable f μ) :
    IsTightMeasureSet {μ.map f} := by
  rw [Measure.map_congr hf.ae_eq_mk]
  exact hf.stronglyMeasurable_mk.isTightMeasureSet_map

end MeasureTheory

namespace TauCeti

variable {Ω E ι κ : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [AddGroup E]
  [IsTopologicalAddGroup E] [PseudoMetrizableSpace E] [T2Space E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω}

/-- Uniformly tight marginal laws give uniformly tight laws of all pairwise differences.
The two families may be dependent, and their index sets may be arbitrary. -/
theorem isTightMeasureSet_range_map_sub
    {X : ι → Ω → E} {Y : κ → Ω → E}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (hY : ∀ j, AEStronglyMeasurable (Y j) μ)
    (htX : IsTightMeasureSet (range fun i ↦ μ.map (X i)))
    (htY : IsTightMeasureSet (range fun j ↦ μ.map (Y j))) :
    IsTightMeasureSet (range fun ij : ι × κ ↦ μ.map (fun ω ↦ X ij.1 ω - Y ij.2 ω)) := by
  -- Work directly with compact differences: the product Borel structure need not be the
  -- product of the Borel structures when the ambient group is not second countable.
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htX htY ⊢
  intro ε hε
  obtain ⟨K, hK, hXK⟩ := htX (ε / 2) (by aesop)
  obtain ⟨L, hL, hYL⟩ := htY (ε / 2) (by aesop)
  let D := (fun z : E × E ↦ z.1 - z.2) '' (K ×ˢ L)
  have hD : IsCompact D := (hK.prod hL).image (continuous_fst.sub continuous_snd)
  refine ⟨D, hD, ?_⟩
  rintro _ ⟨⟨i, j⟩, rfl⟩
  dsimp only
  rw [Measure.map_apply_of_aemeasurable ((hX i).fun_sub (hY j)).aemeasurable
    hD.measurableSet.compl]
  calc
    μ ((fun ω ↦ X i ω - Y j ω) ⁻¹' Dᶜ)
        ≤ μ (X i ⁻¹' Kᶜ ∪ Y j ⁻¹' Lᶜ) := by
          apply measure_mono
          intro ω hω
          by_contra h
          simp only [mem_union, mem_preimage, mem_compl_iff, not_or, not_not] at h
          exact hω ⟨(X i ω, Y j ω), h, rfl⟩
    _ ≤ μ (X i ⁻¹' Kᶜ) + μ (Y j ⁻¹' Lᶜ) := measure_union_le _ _
    _ = (μ.map (X i)) Kᶜ + (μ.map (Y j)) Lᶜ := by
          rw [Measure.map_apply_of_aemeasurable (hX i).aemeasurable hK.measurableSet.compl,
            Measure.map_apply_of_aemeasurable (hY j).aemeasurable hL.measurableSet.compl]
    _ ≤ ε / 2 + ε / 2 := add_le_add (hXK _ (mem_range_self i)) (hYL _ (mem_range_self j))
    _ = ε := ENNReal.add_halves ε

end TauCeti
