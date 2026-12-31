/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple
public import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport

/-!
# Measurable functions valued in the intersection of a compatible couple

Two a.e. strongly measurable endpoint functions whose images agree almost everywhere in the ambient
space have a common strongly measurable representative valued in the fibre intersection.
No separability or completeness of the endpoints is required: the intersection has the subspace
topology of their product. If the second function has σ-finite support up to a null set, the common
representative may be chosen finitely strongly measurable. This lets one approximate compatible
endpoint functions by simple functions taking values in the intersection.
-/

public noncomputable section

open Filter MeasureTheory Set

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V S : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [MeasurableSpace S] {μ : Measure S} (C : CompatibleCouple 𝕜 X₀ X₁ V)
  [IsClosed (C.inter : Set (X₀ × X₁))]

/-- Compatible endpoint functions admit a common strongly measurable intersection-valued
representative, even for nonseparable or incomplete endpoints. -/
theorem exists_stronglyMeasurable_inter {f₀ : S → X₀} {f₁ : S → X₁}
    (h₀ : AEStronglyMeasurable f₀ μ) (h₁ : AEStronglyMeasurable f₁ μ)
    (h : ∀ᵐ s ∂μ, C.embed₀ (f₀ s) = C.embed₁ (f₁ s)) :
    ∃ v : S → C.inter, StronglyMeasurable v ∧
      ∀ᵐ s ∂μ, C.interFst (v s) = f₀ s ∧ C.interSnd (v s) = f₁ s := by
  borelize (X₀ × X₁)
  obtain ⟨g, hg, hgC, hfg⟩ := (h₀.prodMk h₁).exists_stronglyMeasurable_range_subset
    (inferInstance : IsClosed (C.inter : Set (X₀ × X₁))).measurableSet
    ⟨0, C.inter.zero_mem⟩ (h.mono fun _ hs ↦ C.mem_inter_iff.2 hs)
  refine ⟨fun s ↦ ⟨g s, hgC s⟩,
    (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).1 hg, ?_⟩
  filter_upwards [hfg] with s hs
  simp only [interFst_apply, interSnd_apply]
  exact ⟨(congrArg Prod.fst hs).symm, (congrArg Prod.snd hs).symm⟩

/-- If the second compatible endpoint function has σ-finite support up to a null set, the common
intersection-valued representative may be chosen finitely strongly measurable. -/
theorem exists_finStronglyMeasurable_inter {f₀ : S → X₀} {f₁ : S → X₁}
    (h₀ : AEStronglyMeasurable f₀ μ) (h₁ : AEFinStronglyMeasurable f₁ μ)
    (h : ∀ᵐ s ∂μ, C.embed₀ (f₀ s) = C.embed₁ (f₁ s)) :
    ∃ v : S → C.inter, FinStronglyMeasurable v μ ∧
      ∀ᵐ s ∂μ, C.interFst (v s) = f₀ s ∧ C.interSnd (v s) = f₁ s := by
  obtain ⟨v, hv, hvs⟩ := C.exists_stronglyMeasurable_inter h₀ h₁.aestronglyMeasurable h
  obtain ⟨t, ht, hzero, hσ⟩ := h₁.exists_set_sigmaFinite
  have hvzero : v =ᵐ[μ.restrict tᶜ] 0 := by
    filter_upwards [ae_restrict_of_ae hvs, hzero] with s hs h₁s
    apply C.interSnd_injective
    simpa using hs.2.trans h₁s
  have hvfin : AEFinStronglyMeasurable v μ :=
    aefinStronglyMeasurable_iff_aestronglyMeasurable_and_exists_set_sigmaFinite.2
      ⟨hv.aestronglyMeasurable, t, ht, hvzero, hσ⟩
  refine ⟨hvfin.mk v, hvfin.finStronglyMeasurable_mk, ?_⟩
  filter_upwards [hvfin.ae_eq_mk, hvs] with s hs hvs
  simpa [← hs] using hvs

end TauCeti.CompatibleCouple
