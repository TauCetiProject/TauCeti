/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Tight.Basic
public import Mathlib.MeasureTheory.Function.AlmostCompactRange

/-!
# Tight laws without separability of the ambient space

An almost everywhere strongly measurable map into a completely pseudometrizable Borel space
has a tight law under any finite measure, without separability of the ambient space.
Conversely, on a pseudometrizable space with measurable open sets, the identity map is a.e.
strongly measurable under any tight measure.

For two families of a.e. measurable maps into a common pseudometrizable topological
additive group with its Borel measurable structure, uniform tightness of the marginal laws
gives uniform tightness of all pairwise differences. No independence, moment bound, or common
exceptional set over the index families is required. These facts allow tightness arguments
for random series in nonseparable Banach spaces.

The localization and compact-difference arguments follow Hytönen, van Neerven, Veraar and
Weis, *Analysis in Banach Spaces II*, §6.4 (in particular the proof of Theorem 6.4.5).
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped Pointwise

namespace MeasureTheory

variable {Ω Y : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
  [IsCompletelyPseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → Y} in
/-- An a.e. strongly measurable map into a completely pseudometrizable Borel space has a
tight law under a finite measure. No separability assumption on the ambient target is needed. -/
theorem AEStronglyMeasurable.isTightMeasureSet_map (hf : AEStronglyMeasurable f μ) :
    IsTightMeasureSet {μ.map f} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K, hK, hKμ⟩ := hf.exists_isCompact_measure_preimage_compl_le μ hε
  refine ⟨closure K, hK.closure, ?_⟩
  rintro _ rfl
  rw [Measure.map_apply_of_aemeasurable hf.aemeasurable isClosed_closure.measurableSet.compl,
    preimage_compl]
  exact (measure_mono (compl_subset_compl.2 (preimage_mono subset_closure))).trans hKμ.le

/-- On a pseudometrizable space with measurable open sets, the identity is a.e. strongly
measurable under any tight measure, since a countable union of separable compact sets
carries the measure. -/
theorem IsTightMeasureSet.aestronglyMeasurable_id {Y : Type*} [TopologicalSpace Y]
    [PseudoMetrizableSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} (hν : IsTightMeasureSet {ν}) : AEStronglyMeasurable id ν := by
  obtain ⟨K, hK, _, hνK⟩ := hν.exists_seq_isCompact_measure_compl_le
  exact aestronglyMeasurable_id_of_isSeparable
    (IsSeparable.iUnion fun n ↦ (hK n).isSeparable) (hνK ν (mem_singleton ν))

end MeasureTheory

namespace TauCeti

variable {Ω E ι κ : Type*} [MeasurableSpace Ω] [TopologicalSpace E] [AddGroup E]
  [IsTopologicalAddGroup E] [PseudoMetrizableSpace E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω}

/-- For a.e. measurable maps into a pseudometrizable topological additive group
with its Borel measurable structure, uniformly tight marginal laws give uniformly tight laws
of all pairwise differences. The families may be dependent and have arbitrary index sets. -/
theorem isTightMeasureSet_range_map_sub
    {X : ι → Ω → E} {Y : κ → Ω → E}
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hY : ∀ j, AEMeasurable (Y j) μ)
    (htX : IsTightMeasureSet (range fun i ↦ μ.map (X i)))
    (htY : IsTightMeasureSet (range fun j ↦ μ.map (Y j))) :
    IsTightMeasureSet (range fun ij : ι × κ ↦ μ.map (fun ω ↦ X ij.1 ω - Y ij.2 ω)) := by
  -- Work directly with compact differences: the product Borel structure need not be the
  -- product of the Borel structures when the ambient group is not second countable.
  have hXs i : AEStronglyMeasurable (X i) μ :=
    (htX.subset (singleton_subset_iff.2 (mem_range_self i))).aestronglyMeasurable_id
      |>.comp_aemeasurable (hX i)
  have hYs j : AEStronglyMeasurable (Y j) μ :=
    (htY.subset (singleton_subset_iff.2 (mem_range_self j))).aestronglyMeasurable_id
      |>.comp_aemeasurable (hY j)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htX htY ⊢
  intro ε hε
  obtain ⟨K, hK, hXK⟩ := htX (ε / 2) (by aesop)
  obtain ⟨L, hL, hYL⟩ := htY (ε / 2) (by aesop)
  let D := K - L
  have hD : IsCompact D := by simpa only [D, sub_eq_add_neg] using hK.add hL.neg
  refine ⟨closure D, hD.closure, ?_⟩
  rintro _ ⟨⟨i, j⟩, rfl⟩
  dsimp only
  rw [Measure.map_apply_of_aemeasurable ((hXs i).fun_sub (hYs j)).aemeasurable
    isClosed_closure.measurableSet.compl]
  calc
    μ ((fun ω ↦ X i ω - Y j ω) ⁻¹' (closure D)ᶜ)
        ≤ μ (X i ⁻¹' Kᶜ ∪ Y j ⁻¹' Lᶜ) := by
          apply measure_mono
          simp only [preimage_compl, ← compl_inter, compl_subset_compl]
          intro ω hω
          exact subset_closure (Set.sub_mem_sub hω.1 hω.2)
    _ ≤ μ (X i ⁻¹' Kᶜ) + μ (Y j ⁻¹' Lᶜ) := measure_union_le _ _
    _ ≤ (μ.map (X i)) Kᶜ + (μ.map (Y j)) Lᶜ :=
          add_le_add (Measure.le_map_apply (hX i) Kᶜ) (Measure.le_map_apply (hY j) Lᶜ)
    _ ≤ ε / 2 + ε / 2 := add_le_add (hXK _ (mem_range_self i)) (hYL _ (mem_range_self j))
    _ = ε := ENNReal.add_halves ε

end TauCeti
