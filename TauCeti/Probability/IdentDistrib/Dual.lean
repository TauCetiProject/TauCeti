/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.CramerWold
public import TauCeti.Probability.IdentDistrib.Embedding

/-!
# Identifying strongly measurable laws by scalar projections

Two almost everywhere strongly measurable random vectors have the same law if their images
under every continuous real linear functional have the same law. The ambient normed space need
be neither complete nor separable: a common closed separable subspace of its completion carries
both laws. This form of the Cramér–Wold device applies to prescribed weak limits of random series.

## References

* H. Cramér and H. Wold, *Some theorems on distribution functions*, J. London Math. Soc. **11**
  (1936), 290–294.
-/

public section

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology

/-- The laws of almost everywhere strongly measurable random vectors in a real normed space
are determined by their continuous linear scalar projections. No completeness or separability
of the ambient space is required. -/
theorem MeasureTheory.AEStronglyMeasurable.identDistrib_of_dual {E Ω Ω' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    [IsFiniteMeasure μ] {f : Ω → E} {g : Ω' → E}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g ν)
    (h : ∀ L : StrongDual ℝ E, IdentDistrib (L ∘ f) (L ∘ g) μ ν) :
    IdentDistrib f g μ ν := by
  have : IsFiniteMeasure (ν.map ((0 : StrongDual ℝ E) ∘ g)) := by
    rw [← (h 0).map_eq]
    infer_instance
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_of_map (h 0).aemeasurable_snd
  let C := UniformSpace.Completion E
  let e : E →L[ℝ] C := UniformSpace.Completion.toComplL
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  have hf' := e.continuous.comp_aestronglyMeasurable hf
  have hg' := e.continuous.comp_aestronglyMeasurable hg
  obtain ⟨s, hs, hfs⟩ := hf'.isSeparable_ae_range
  obtain ⟨t, ht, hgt⟩ := hg'.isSeparable_ae_range
  let V := (Submodule.span ℝ (s ∪ t)).topologicalClosure
  have hVc : IsClosed (V : Set C) := Submodule.isClosed_topologicalClosure _
  have hVs : IsSeparable (V : Set C) := by
    simpa only [V, Submodule.topologicalClosure_coe] using ((hs.union ht).span (R := ℝ)).closure
  let : SeparableSpace V := hVs.separableSpace
  let : CompleteSpace V := hVc.completeSpace_coe
  have hfV : ∀ᵐ ω ∂μ, e (f ω) ∈ V := hfs.mono fun ω hω ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl hω))
  have hgV : ∀ᵐ ω ∂ν, e (g ω) ∈ V := hgt.mono fun ω hω ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr hω))
  obtain ⟨f₁, hf₁, hf₁V, hff₁⟩ := hf'.aemeasurable.exists_ae_eq_range_subset hfV
    ⟨0, V.zero_mem⟩
  obtain ⟨g₁, hg₁, hg₁V, hgg₁⟩ := hg'.aemeasurable.exists_ae_eq_range_subset hgV
    ⟨0, V.zero_mem⟩
  let f₀ : Ω → V := fun ω ↦ ⟨f₁ ω, hf₁V (Set.mem_range_self ω)⟩
  let g₀ : Ω' → V := fun ω ↦ ⟨g₁ ω, hg₁V (Set.mem_range_self ω)⟩
  have hf₀ : Measurable f₀ := hf₁.subtype_mk
  have hg₀ : Measurable g₀ := hg₁.subtype_mk
  have hid : IdentDistrib f₀ g₀ μ ν := by
    refine ⟨hf₀.aemeasurable, hg₀.aemeasurable, Measure.ext_of_map_dual fun L ↦ ?_⟩
    rw [Measure.map_map L.measurable hf₀, Measure.map_map L.measurable hg₀]
    obtain ⟨M, hM, -⟩ := exists_extension_norm_eq V L
    have hLf : (M.comp e) ∘ f =ᵐ[μ] L ∘ f₀ := hff₁.mono fun ω hω ↦ by
      simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, hω] using hM (f₀ ω)
    have hLg : (M.comp e) ∘ g =ᵐ[ν] L ∘ g₀ := hgg₁.mono fun ω hω ↦ by
      simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, hω] using hM (g₀ ω)
    exact ((IdentDistrib.of_ae_eq (h (M.comp e)).aemeasurable_fst hLf).symm.trans
      (h (M.comp e)) |>.trans
      (IdentDistrib.of_ae_eq (h (M.comp e)).aemeasurable_snd hLg)).map_eq
  have hid' : IdentDistrib (e ∘ f) (e ∘ g) μ ν :=
    (IdentDistrib.of_ae_eq hf'.aemeasurable hff₁).trans
      ((hid.comp measurable_subtypeVal).trans
        (IdentDistrib.of_ae_eq hg'.aemeasurable hgg₁).symm)
  exact (UniformSpace.Completion.coe_isometry (α := E)).isEmbedding.isInducing.identDistrib_iff
    hf.aemeasurable hg.aemeasurable |>.1 hid'
