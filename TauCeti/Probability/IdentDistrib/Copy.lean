/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IdentDistrib.Conditional
public import TauCeti.Probability.Kernel.Randomization
import TauCeti.Probability.IdentDistrib.Embedding
import TauCeti.Probability.Kernel.Composition.KernelLemmas

/-!
# Common conditional copies

Two variables with the same conditional law admit a common copy driven by fresh uniform
noise. The copy depends only on the conditioning variable and that noise. Each original
variable and the copy form a conditionally exchangeable pair. This is the sampling step
in comparing tangent martingale differences through a common conditional copy.

The joint-law calculation keeps the conditioning variable: given its value, the original
variable and its copy have the product of two copies of the conditional law. The source
and the conditioning space need not be standard Borel. Only the space being sampled has
that assumption in the existence theorem. The sampler is supplied by Mathlib's
`ProbabilityTheory.Kernel.exists_measurable_map_eq_unitInterval`.

On a finite measure space, almost everywhere strongly measurable variables with values in a
complete metric space, conditioned on a sub-σ-algebra, have strongly measurable versions that
take values in the closure of their ranges, a separable complete space and so standard Borel.
This gives a jointly strongly measurable copy without any separability assumption on the space
(`TauCeti.CondIdentDistrib.exists_common_exchangeable_copy_of_aestronglyMeasurable`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, Theorems 4.4.9–4.4.14, pp. 324–328.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Lemma 4.22.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory unitInterval

namespace TauCeti

variable {Ω α β ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
  [MeasurableSpace β] [MeasurableSpace ξ]
  {μ : Measure Ω} {ρ : Measure ξ}
  {X Y : Ω → α} {Z : Ω → β}

section SFinite

variable [SFinite μ] [SFinite ρ]

/-- The joint law of an observation, an original variable, and a fresh conditional copy.
The sampler reads only the observation and independent noise. Its joint law with the
original variable is the product of their common conditional kernel. -/
theorem map_conditional_copy_eq_compProd
    (hX : Measurable X) (hZ : Measurable Z) (κ : Kernel β α)
    (hκ : μ.map (fun ω ↦ (Z ω, X ω)) = (μ.map Z) ⊗ₘ κ)
    {c : β → ξ → α} (hc : Measurable (Function.uncurry c))
    (hcopy : ∀ z, ρ.map (c z) = κ z) :
    (μ.prod ρ).map (fun p ↦ ((Z p.1, X p.1), c (Z p.1) p.2)) =
      ((μ.map Z) ⊗ₘ κ) ⊗ₘ Kernel.prodMkRight α κ := by
  let W : Ω → β × α := fun ω ↦ (Z ω, X ω)
  have hW : Measurable W := hZ.prodMk hX
  have hc' : Measurable (fun p : (β × α) × ξ ↦ c p.1.1 p.2) :=
    hc.comp (measurable_fst.fst.prodMk measurable_snd)
  have h := (Kernel.prodMkRight α κ).map_prod_eq_compProd_of_map
    (μ := μ.map W) ρ (fun z u ↦ c z.1 u) hc' (fun z ↦ hcopy z.1)
  have hprod : (μ.prod ρ).map (Prod.map W id) = (μ.map W).prod ρ := by
    simpa only [Measure.map_id] using
      (Measure.map_prod_map μ ρ hW measurable_id).symm
  rw [← hprod, Measure.map_map (measurable_fst.prodMk hc')
    (hW.prodMap measurable_id)] at h
  simpa only [W, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, hκ] using h

/-- A variable and a fresh draw from its conditional law are conditionally exchangeable.
This formulation accepts any measurable sampler and any s-finite law for its noise. -/
theorem condIdentDistrib_swap_conditional_copy
    (hX : Measurable X) (hZ : Measurable Z) (κ : Kernel β α)
    (hκ : μ.map (fun ω ↦ (Z ω, X ω)) = (μ.map Z) ⊗ₘ κ)
    {c : β → ξ → α} (hc : Measurable (Function.uncurry c))
    (hcopy : ∀ z, ρ.map (c z) = κ z) :
    CondIdentDistrib (MeasurableSpace.comap (fun p : Ω × ξ ↦ Z p.1) inferInstance)
      (fun p ↦ (X p.1, c (Z p.1) p.2))
      (fun p ↦ (c (Z p.1) p.2, X p.1)) (μ.prod ρ) := by
  have hcode : Measurable (fun p : Ω × ξ ↦ c (Z p.1) p.2) :=
    hc.comp ((hZ.comp measurable_fst).prodMk measurable_snd)
  have := κ.isSFiniteKernel_of_map_eq ρ c hc hcopy
  have hjoint := map_conditional_copy_eq_compProd hX hZ κ hκ hc hcopy
  have hswap : (μ.prod ρ).map (fun p ↦ ((Z p.1, c (Z p.1) p.2), X p.1)) =
      ((μ.map Z) ⊗ₘ κ) ⊗ₘ Kernel.prodMkRight α κ := by
    rw [← Measure.map_compProd_prodMkRight_comm (μ.map Z) κ κ, ← hjoint,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hident : IdentDistrib
      (fun p : Ω × ξ ↦ ((Z p.1, X p.1), c (Z p.1) p.2))
      (fun p ↦ ((Z p.1, c (Z p.1) p.2), X p.1)) (μ.prod ρ) (μ.prod ρ) :=
    ⟨(((hZ.comp measurable_fst).prodMk (hX.comp measurable_fst)).prodMk hcode).aemeasurable,
      (((hZ.comp measurable_fst).prodMk hcode).prodMk (hX.comp measurable_fst)).aemeasurable,
      hjoint.trans hswap.symm⟩
  have hreorder : Measurable (fun p : (β × α) × α ↦ ((p.1.2, p.2), p.1.1)) := by fun_prop
  exact (hident.comp hreorder).condIdentDistrib_comap

end SFinite

/-- Variables with the same conditional law have a common conditional copy on a product
with a fresh uniform variable. The sampler is jointly measurable, realizes the regular
conditional law at every observation, and is conditionally exchangeable with each original
variable. Only the sampled space must be nonempty and standard Borel. -/
theorem CondIdentDistrib.exists_common_exchangeable_copy
    [IsFiniteMeasure μ] [StandardBorelSpace α] [Nonempty α]
    (h : CondIdentDistrib (MeasurableSpace.comap Z inferInstance) X Y μ)
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    ∃ c : β → I → α, Measurable (Function.uncurry c) ∧
      (∀ z, (volume : Measure I).map (c z) = condDistrib X Z μ z) ∧
      CondIdentDistrib (MeasurableSpace.comap (fun p : Ω × I ↦ Z p.1) inferInstance)
        (fun p ↦ (X p.1, c (Z p.1) p.2))
        (fun p ↦ (c (Z p.1) p.2, X p.1)) (μ.prod volume) ∧
      CondIdentDistrib (MeasurableSpace.comap (fun p : Ω × I ↦ Z p.1) inferInstance)
        (fun p ↦ (Y p.1, c (Z p.1) p.2))
        (fun p ↦ (c (Z p.1) p.2, Y p.1)) (μ.prod volume) := by
  obtain ⟨c, hc, hcopy⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib X Z μ)
  have hκ := (compProd_map_condDistrib (μ := μ) hZ.aemeasurable hX.aemeasurable).symm
  have hXY := (h.prodMk hZ.comap_le (Measurable.of_comap_le le_rfl)).identDistrib
  have hYX : μ.map (fun ω ↦ (Z ω, Y ω)) = μ.map (fun ω ↦ (Z ω, X ω)) :=
    (hXY.comp measurable_swap).map_eq.symm
  exact ⟨c, hc, hcopy,
    condIdentDistrib_swap_conditional_copy hX hZ _ hκ hc hcopy,
    condIdentDistrib_swap_conditional_copy hY hZ _ (hYX.trans hκ) hc hcopy⟩

end TauCeti

namespace TauCeti

variable {Ω E : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [MetricSpace E] [CompleteSpace E] [Nonempty E] [MeasurableSpace E] [BorelSpace E]
  {X Y : Ω → E}

/-- On a finite measure space, almost everywhere strongly measurable variables with values in a
complete metric space and with the same conditional law given a sub-σ-algebra `m` have a common
conditional copy driven by fresh uniform noise. The copy is jointly strongly measurable for `m`
and the noise, and given `m` it is conditionally exchangeable with each original variable. No
separability of the space is assumed: strongly measurable versions of the variables take values
in the closure of their ranges, which is separable. -/
theorem CondIdentDistrib.exists_common_exchangeable_copy_of_aestronglyMeasurable
    [IsFiniteMeasure μ] (h : CondIdentDistrib m X Y μ) (hm : m ≤ mΩ)
    (hX : AEStronglyMeasurable X μ) :
    ∃ c : Ω → I → E,
      StronglyMeasurable[@Prod.instMeasurableSpace Ω I m _] (Function.uncurry c) ∧
      CondIdentDistrib (m.comap Prod.fst) (fun p : Ω × I ↦ (X p.1, c p.1 p.2))
        (fun p ↦ (c p.1 p.2, X p.1)) (μ.prod volume) ∧
      CondIdentDistrib (m.comap Prod.fst) (fun p : Ω × I ↦ (Y p.1, c p.1 p.2))
        (fun p ↦ (c p.1 p.2, Y p.1)) (μ.prod volume) := by
  -- Pass to strongly measurable versions of both variables.
  have hY : AEStronglyMeasurable Y μ := h.identDistrib.aestronglyMeasurable_snd hX
  set X₀ := hX.mk X
  set Y₀ := hY.mk Y
  have hX₀ : StronglyMeasurable X₀ := hX.stronglyMeasurable_mk
  have hY₀ : StronglyMeasurable Y₀ := hY.stronglyMeasurable_mk
  -- Both versions take values in a closed separable set, which is a standard Borel space.
  set S : Set E := closure ({Classical.arbitrary E} ∪ (Set.range X₀ ∪ Set.range Y₀))
  have hS : TopologicalSpace.IsSeparable S :=
    ((Set.countable_singleton (Classical.arbitrary E)).isSeparable.union
      (hX₀.isSeparable_range.union hY₀.isSeparable_range)).closure
  have : CompleteSpace S := isClosed_closure.completeSpace_coe
  have : TopologicalSpace.SeparableSpace S := hS.separableSpace
  have : Nonempty S := ⟨⟨Classical.arbitrary E, subset_closure (by simp)⟩⟩
  let X' : Ω → S := fun ω ↦ ⟨X₀ ω, subset_closure (by simp)⟩
  let Y' : Ω → S := fun ω ↦ ⟨Y₀ ω, subset_closure (by simp)⟩
  have hX' : Measurable X' := hX₀.measurable.subtype_mk
  have hY' : Measurable Y' := hY₀.measurable.subtype_mk
  have h' : CondIdentDistrib (m.comap id) X' Y' μ := by
    rw [MeasurableSpace.comap_id, condIdentDistrib_iff]
    intro s hs
    exact (Topology.IsInducing.subtypeVal.identDistrib_iff hX'.aemeasurable
      hY'.aemeasurable).1 (condIdentDistrib_iff.1 (h.congr hX.ae_eq_mk hY.ae_eq_mk) s hs)
  obtain ⟨c, hc, -, hcX, hcY⟩ := @CondIdentDistrib.exists_common_exchangeable_copy Ω S Ω mΩ _ m μ
    X' Y' id _ _ _ h' hX' hY' (measurable_id'' hm)
  have hval : Measurable (Prod.map ((↑) : S → E) ((↑) : S → E)) :=
    measurable_subtypeVal.prodMap measurable_subtypeVal
  -- Transfer the exchangeability back to the original variables.
  have hfst := (measurePreserving_fst (μ := μ) (ν := (volume : Measure I))).quasiMeasurePreserving
  have hXe := hfst.ae_eq_comp hX.ae_eq_mk
  have hYe := hfst.ae_eq_comp hY.ae_eq_mk
  refine ⟨fun ω u ↦ c ω u, ?_, (hcX.comp hval).congr ?_ ?_, (hcY.comp hval).congr ?_ ?_⟩
  · exact continuous_subtypeVal.comp_stronglyMeasurable (@Measurable.stronglyMeasurable _ _ _
      (@Prod.instMeasurableSpace Ω I m _) _ _ _ _ _ hc)
  · filter_upwards [hXe] with p hp
    simp only [Function.comp_apply] at hp
    simp [X', X₀, hp]
  · filter_upwards [hXe] with p hp
    simp only [Function.comp_apply] at hp
    simp [X', X₀, hp]
  · filter_upwards [hYe] with p hp
    simp only [Function.comp_apply] at hp
    simp [Y', Y₀, hp]
  · filter_upwards [hYe] with p hp
    simp only [Function.comp_apply] at hp
    simp [Y', Y₀, hp]

end TauCeti
