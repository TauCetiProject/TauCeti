/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IdentDistrib.Conditional
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# Borel substitutions of joint laws

Equality of joint laws is preserved by Borel substitutions of almost everywhere
strongly measurable coordinates, even in nonseparable spaces. The product of the Borel
σ-algebras need not be the Borel σ-algebra of the product. Essentially separable ranges
allow a Borel substitution to be replaced by a measurable map on the product
σ-algebra. This permits arithmetic on joint laws of Banach-valued variables without a
separability assumption on their ambient spaces.

Continuous substitutions with measurable fixed-input sections also preserve conditional
laws on sigma-finite conditioning levels, without separability assumptions.

The measurable-extension argument follows
`ProbabilityTheory.IdentDistrib.comp_of_measurable_borel_prod`, using Mathlib's joint
measurability theorem for continuous substitutions with measurable sections.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, pp. 321–323.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace ProbabilityTheory.IdentDistrib

variable {Ω Ω' E F G : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace F] [PseudoMetrizableSpace F] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace G]
  {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → E} {f' : Ω' → E}
  {g : Ω → F} {g' : Ω' → F}

/-- Substitutions measurable for the Borel σ-algebra of the product preserve joint laws
of a.e. strongly measurable coordinates.
The ambient spaces may be nonseparable; only the first pair needs explicit strong
measurability hypotheses, since its joint law transfers these to the second pair. -/
theorem comp_of_measurable_borel_prod
    (h : IdentDistrib (fun ω ↦ (f ω, g ω)) (fun ω ↦ (f' ω, g' ω)) μ ν)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {u : E × F → G} (hu : @Measurable (E × F) G (borel (E × F)) _ u) :
    IdentDistrib (fun ω ↦ u (f ω, g ω)) (fun ω ↦ u (f' ω, g' ω)) μ ν := by
  obtain ⟨s, hs, hfs⟩ := hf.isSeparable_ae_range
  obtain ⟨t, ht, hgt⟩ := hg.isSeparable_ae_range
  let S := closure s
  let T := closure t
  let : SecondCountableTopology S := hs.closure.secondCountableTopology
  let : SecondCountableTopology T := ht.closure.secondCountableTopology
  let e : S × T → E × F := fun z ↦ (z.1.val, z.2.val)
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtypeVal isClosed_closure.measurableSet).prodMap
      (MeasurableEmbedding.subtypeVal isClosed_closure.measurableSet)
  have humeas : Measurable (u ∘ e) :=
    hu.comp ((continuous_subtypeVal.prodMap continuous_subtypeVal).borel_measurable.mono
      OpensMeasurableSpace.borel_le le_rfl)
  obtain ⟨v, hv, hve⟩ := he.exists_measurable_extend humeas (fun z ↦ ⟨u z⟩)
  have heq (x : E) (y : F) (hx : x ∈ S) (hy : y ∈ T) : v (x, y) = u (x, y) :=
    congrFun hve (⟨x, hx⟩, ⟨y, hy⟩)
  have hS : ∀ᵐ ω ∂μ, f ω ∈ S := hfs.mono fun _ hx ↦ subset_closure hx
  have hT : ∀ᵐ ω ∂μ, g ω ∈ T := hgt.mono fun _ hx ↦ subset_closure hx
  have hS' := (h.comp measurable_fst).ae_mem_snd isClosed_closure.measurableSet hS
  have hT' := (h.comp measurable_snd).ae_mem_snd isClosed_closure.measurableSet hT
  have hleft : (fun ω ↦ v (f ω, g ω)) =ᵐ[μ] fun ω ↦ u (f ω, g ω) := by
    filter_upwards [hS, hT] with ω hx hy using heq _ _ hx hy
  have hright : (fun ω ↦ v (f' ω, g' ω)) =ᵐ[ν] fun ω ↦ u (f' ω, g' ω) := by
    filter_upwards [hS', hT'] with ω hx hy using heq _ _ hx hy
  exact ((IdentDistrib.of_ae_eq (h.comp hv).aemeasurable_fst hleft).symm.trans
    (h.comp hv)).trans (IdentDistrib.of_ae_eq (h.comp hv).aemeasurable_snd hright)

end ProbabilityTheory.IdentDistrib

namespace TauCeti.CondIdentDistrib

variable {Ω E F G : Type*} {m mΩ : MeasurableSpace Ω}
  [TopologicalSpace E] [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace F] [PseudoMetrizableSpace F] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace G] {μ : Measure Ω} {f f' : Ω → E} {g g' : Ω → F}

/-- Borel substitutions preserve joint conditional laws of a.e. strongly measurable
coordinates, without a separability hypothesis on the ambient spaces. The substitution
need only be measurable for the Borel σ-algebra of the topological product. -/
theorem comp_of_measurable_borel_prod
    (h : CondIdentDistrib m (fun ω ↦ (f ω, g ω)) (fun ω ↦ (f' ω, g' ω)) μ)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {u : E × F → G} (hu : @Measurable (E × F) G (borel (E × F)) _ u) :
    CondIdentDistrib m (fun ω ↦ u (f ω, g ω)) (fun ω ↦ u (f' ω, g' ω)) μ :=
  condIdentDistrib_iff.mpr fun s hs ↦
    (condIdentDistrib_iff.mp h s hs).comp_of_measurable_borel_prod hf.restrict hg.restrict hu

end TauCeti.CondIdentDistrib

namespace TauCeti.CondIdentDistrib

variable {Ω E F : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [TopologicalSpace E] [MetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace F] [PseudoMetrizableSpace F] [MeasurableSpace F] [BorelSpace F]
  {f g : Ω → E}

/-- A continuous substitution with past-measurable fixed-input sections preserves
conditional laws. Neither the input nor the output space has to be separable. Strong
measurability is required only for the first input; equality of laws supplies the common
essentially separable range. -/
theorem apply_of_forall_of_continuous (h : CondIdentDistrib m f g μ)
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)] (hf : AEStronglyMeasurable f μ)
    {u : Ω → E → F} (hu : ∀ x, Measurable[m] fun ω ↦ u ω x)
    (hc : ∀ ω, Continuous (u ω)) :
    CondIdentDistrib m (fun ω ↦ u ω (f ω)) (fun ω ↦ u ω (g ω)) μ := by
  obtain ⟨s, hs, hfs⟩ := hf.isSeparable_ae_range
  let S := closure s
  let : SecondCountableTopology S := hs.closure.secondCountableTopology
  have hS : ∀ᵐ ω ∂μ, f ω ∈ S := hfs.mono fun _ hx ↦ subset_closure hx
  have hS' := h.identDistrib.ae_mem_snd isClosed_closure.measurableSet hS
  -- The second factor records the past, with its own sigma-algebra.
  let : MeasurableSpace Ω := m
  let e : S × Ω → E × Ω := fun z ↦ (z.1.val, z.2)
  have he : MeasurableEmbedding e :=
    (MeasurableEmbedding.subtypeVal isClosed_closure.measurableSet).prodMap .id
  have humeas : Measurable (fun z : S × Ω ↦ u z.2 z.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ (hc ω).comp continuous_subtypeVal) (fun x ↦ hu x)
  obtain ⟨v, hv, hve⟩ := he.exists_measurable_extend humeas (fun z ↦ ⟨u z.2 z.1⟩)
  have heq (x : E) (ω : Ω) (hx : x ∈ S) : v (x, ω) = u ω x :=
    congrFun hve (⟨x, hx⟩, ω)
  have hjoint := h.comp_prodMk hm (v := id) measurable_id hv
  exact hjoint.congr (hS.mono fun ω hx ↦ heq _ _ hx)
    (hS'.mono fun ω hx ↦ heq _ _ hx)

end TauCeti.CondIdentDistrib
