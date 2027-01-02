/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.Optional
import Mathlib.MeasureTheory.Function.Piecewise
import TauCeti.Probability.Process.StoppedValue.Basic

/-!
# Optional processes

A process `X : ι → Ω → E` is optional for a filtration `F`, written
`MeasureTheory.IsStronglyOptional F X`, if `(t, ω) ↦ X t ω` is strongly measurable for the optional
σ-algebra `F.optional`. Optional processes are stable under the pointwise algebraic operations,
under continuous maps, under restriction to an optional set
(`MeasureTheory.IsStronglyOptional.indicator`) and under pointwise limits
(`MeasureTheory.isStronglyOptional_of_tendsto`).

Predictable processes are optional
(`MeasureTheory.IsStronglyPredictable.isStronglyOptional`), and so are strongly adapted càdlàg
processes with values in a pseudometrizable space
(`MeasureTheory.StronglyAdapted.isStronglyOptional_of_isCadlag`). Optional processes are strongly
progressive (`MeasureTheory.IsStronglyOptional.isStronglyProgressive`) and strongly adapted
(`MeasureTheory.IsStronglyOptional.stronglyAdapted`). When time is countable, the optional
processes are exactly the strongly adapted ones, for values in any topological space
(`MeasureTheory.isStronglyOptional_iff_stronglyAdapted`).

For a stopping time `τ`, the event that `τ` is finite and `(τ ω, ω) ∈ B` is known at `τ` when
the set `B` is progressive
(`MeasureTheory.IsStoppingTime.measurableSet_snd_stochGraph_inter_of_progressive`), in particular
when `B` is optional (`MeasureTheory.IsStoppingTime.measurableSet_snd_image_stochGraph_inter`).
Consequently the value at `τ` of an optional process, set to `0` where `τ` is infinite, is strongly
measurable for the σ-algebra of `τ`
(`MeasureTheory.IsStronglyOptional.stronglyMeasurable_indicator_stoppedValue`), for values in an
arbitrary topological space with a zero. The filtration need be neither complete nor right
continuous.

Conversely, for a variable `ξ` which is strongly measurable for the σ-algebra of `τ`, the process
equal to `ξ` on the graph of `τ` and to `0` elsewhere is optional
(`MeasureTheory.IsStoppingTime.isStronglyOptional_indicator_stochGraph`).

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, Chapter IV.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §3 and §5.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter 3.

## Provenance

The definition `MeasureTheory.IsStronglyOptional` and the declarations
`MeasurableSet.optional_of_predictable`,
`MeasureTheory.IsStronglyPredictable.isStronglyOptional`,
`MeasureTheory.IsStronglyOptional.isStronglyProgressive` and
`MeasureTheory.IsStronglyOptional.stronglyMeasurable_indicator_stoppedValue` are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/GeneralTheory/Optional.lean` by Rémy Degenne.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

variable {ι Ω E : Type*} {m : MeasurableSpace Ω}

namespace MeasureTheory

/-- A process is optional if it is strongly measurable with respect to the optional σ-algebra. -/
def IsStronglyOptional [Preorder ι] [TopologicalSpace ι] [TopologicalSpace E]
    (F : Filtration ι m) (X : ι → Ω → E) : Prop :=
  StronglyMeasurable[F.optional] (Function.uncurry X)

/-- A process is optional if and only if `(t, ω) ↦ X t ω` is strongly measurable for the optional
σ-algebra. -/
theorem isStronglyOptional_iff [Preorder ι] [TopologicalSpace ι] [TopologicalSpace E]
    {F : Filtration ι m} {X : ι → Ω → E} :
    IsStronglyOptional F X ↔ StronglyMeasurable[F.optional] (Function.uncurry X) :=
  Iff.rfl

section Operations

variable [Preorder ι] [TopologicalSpace ι] [TopologicalSpace E] {F : Filtration ι m}
  {X Y : ι → Ω → E}

/-- A process constant in time and in the sample point is optional. -/
theorem isStronglyOptional_const (F : Filtration ι m) (c : E) :
    IsStronglyOptional F (fun _ _ ↦ c : ι → Ω → E) :=
  stronglyMeasurable_const

/-- A pointwise limit of optional processes, along a countably generated filter, is optional. -/
theorem isStronglyOptional_of_tendsto [PseudoMetrizableSpace E] {κ : Type*} (l : Filter κ)
    [l.NeBot] [l.IsCountablyGenerated] {U : κ → ι → Ω → E} (hU : ∀ k, IsStronglyOptional F (U k))
    (h : Tendsto U l (𝓝 X)) : IsStronglyOptional F X :=
  stronglyMeasurable_of_tendsto l hU <| tendsto_pi_nhds.mpr fun p ↦
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h p.1) p.2

namespace IsStronglyOptional

/-- The pointwise product of two optional processes is optional. -/
@[to_additive /-- The pointwise sum of two optional processes is optional. -/]
protected theorem mul [Mul E] [ContinuousMul E] (hX : IsStronglyOptional F X)
    (hY : IsStronglyOptional F Y) : IsStronglyOptional F (fun t ω ↦ X t ω * Y t ω) :=
  StronglyMeasurable.mul hX hY

/-- The pointwise inverse of an optional process is optional. -/
@[to_additive /-- The pointwise negation of an optional process is optional. -/]
protected theorem inv [Inv E] [ContinuousInv E] (hX : IsStronglyOptional F X) :
    IsStronglyOptional F (fun t ω ↦ (X t ω)⁻¹) :=
  StronglyMeasurable.inv hX

/-- The pointwise inverse of an optional process with values in a metrizable group with zero, such
as `ℝ` or `ℂ`, is optional. The process may vanish, and its inverse is then `0`. -/
protected theorem inv₀ [GroupWithZero E] [ContinuousInv₀ E] [MetrizableSpace E]
    (hX : IsStronglyOptional F X) : IsStronglyOptional F (fun t ω ↦ (X t ω)⁻¹) :=
  StronglyMeasurable.inv₀ hX

/-- The pointwise quotient of two optional processes is optional. -/
@[to_additive sub /-- The pointwise difference of two optional processes is optional. -/]
protected theorem div' [Div E] [ContinuousDiv E] (hX : IsStronglyOptional F X)
    (hY : IsStronglyOptional F Y) : IsStronglyOptional F (fun t ω ↦ X t ω / Y t ω) :=
  StronglyMeasurable.div' hX hY

/-- The pointwise quotient of two optional processes with values in a metrizable group with zero,
such as `ℝ` or `ℂ`, is optional. The denominator may vanish, and the quotient is then `0`. -/
protected theorem div [GroupWithZero E] [ContinuousMul E] [ContinuousInv₀ E] [MetrizableSpace E]
    (hX : IsStronglyOptional F X) (hY : IsStronglyOptional F Y) :
    IsStronglyOptional F (fun t ω ↦ X t ω / Y t ω) :=
  StronglyMeasurable.div hX hY

/-- Scalar multiplication by a constant preserves optionality. -/
protected theorem const_smul {𝕜 : Type*} [SMul 𝕜 E] [ContinuousConstSMul 𝕜 E]
    (hX : IsStronglyOptional F X) (c : 𝕜) : IsStronglyOptional F (fun t ω ↦ c • X t ω) :=
  StronglyMeasurable.const_smul hX c

/-- The pointwise product of an optional scalar process and an optional process is optional. -/
protected theorem smul {𝕜 : Type*} [TopologicalSpace 𝕜] [SMul 𝕜 E] [ContinuousSMul 𝕜 E]
    {c : ι → Ω → 𝕜} (hc : IsStronglyOptional F c) (hX : IsStronglyOptional F X) :
    IsStronglyOptional F (fun t ω ↦ c t ω • X t ω) :=
  StronglyMeasurable.smul hc hX

/-- The image of an optional process by a continuous map is optional. -/
theorem continuous_comp {G : Type*} [TopologicalSpace G] (hX : IsStronglyOptional F X)
    {g : E → G} (hg : Continuous g) : IsStronglyOptional F (fun t ω ↦ g (X t ω)) :=
  hg.comp_stronglyMeasurable hX

/-- The norm of an optional process is optional. -/
protected theorem norm {E : Type*} [SeminormedAddGroup E] {X : ι → Ω → E}
    (hX : IsStronglyOptional F X) : IsStronglyOptional F (fun t ω ↦ ‖X t ω‖) :=
  hX.continuous_comp continuous_norm

/-- An optional process, set to `0` outside an optional set, is optional. -/
protected theorem indicator [Zero E] (hX : IsStronglyOptional F X) {B : Set (ι × Ω)}
    (hB : MeasurableSet[F.optional] B) :
    IsStronglyOptional F (fun t ω ↦ B.indicator (Function.uncurry X) (t, ω)) :=
  StronglyMeasurable.indicator hX hB

end IsStronglyOptional

end Operations

namespace IsStronglyOptional

variable [TopologicalSpace E] {X : ι → Ω → E}

/-- An optional process is optional for every larger filtration. -/
theorem mono_filtration [Preorder ι] [TopologicalSpace ι] {F G : Filtration ι m}
    (hX : IsStronglyOptional F X) (h : F ≤ G) : IsStronglyOptional G X :=
  hX.mono (Filtration.optional_mono h)

/-- An optional process is strongly adapted, on any time index. -/
theorem stronglyAdapted [Preorder ι] [TopologicalSpace ι] {F : Filtration ι m}
    (hX : IsStronglyOptional F X) : StronglyAdapted F X :=
  fun t ↦ hX.comp_measurable (F.measurable_prodMk_optional t)

/-- An optional process is strongly progressive. -/
theorem isStronglyProgressive [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] {F : Filtration ι m}
    (hX : IsStronglyOptional F X) : IsStronglyProgressive F X :=
  fun t ↦ hX.comp_measurable (F.measurable_inclusion_optional t)

end IsStronglyOptional

/-- Every strongly adapted càdlàg process into a pseudometrizable space is optional, with no
completeness or right continuity of the filtration, and no second countability or measurable space
assumption on `E`. -/
theorem StronglyAdapted.isStronglyOptional_of_isCadlag [ConditionallyCompleteLinearOrderBot ι]
    [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [TopologicalSpace E] [PseudoMetrizableSpace E] {F : Filtration ι m} {X : ι → Ω → E}
    (hX : StronglyAdapted F X) (hc : ∀ ω, IsCadlag (X · ω)) : IsStronglyOptional F X := by
  borelize ι E
  have hprog : IsStronglyProgressive F X :=
    hX.isStronglyProgressive_of_isRightContinuous fun ω ↦ (hc ω).isRightContinuous
  obtain ⟨seq : ℕ → ι, hseq⟩ := (atTop : Filter ι).exists_seq_tendsto
  have hsep : IsSeparable (⋃ n : ℕ, range fun p : Iic (seq n) × Ω ↦ X p.1 p.2) :=
    .iUnion fun n ↦ (hprog (seq n)).isSeparable_range
  refine stronglyMeasurable_iff_measurable_separable.mpr
    ⟨hX.measurable_optional_of_isCadlag hc, hsep.mono ?_⟩
  rintro _ ⟨⟨t, ω⟩, rfl⟩
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp hseq t).exists
  exact mem_iUnion.mpr ⟨n, ⟨⟨t, hn⟩, ω⟩, rfl⟩

/-- When time is countable, a process is optional if and only if it is strongly adapted. The values
may lie in any topological space. -/
theorem isStronglyOptional_iff_stronglyAdapted [LinearOrder ι] [TopologicalSpace ι]
    [OrderClosedTopology ι] [Countable ι] [TopologicalSpace E]
    {F : Filtration ι m} {X : ι → Ω → E} : IsStronglyOptional F X ↔ StronglyAdapted F X := by
  refine ⟨IsStronglyOptional.stronglyAdapted, fun hX ↦ ?_⟩
  cases isEmpty_or_nonempty Ω with
  | inl _ => exact .of_subsingleton_dom
  | inr _ =>
    let _ : MeasurableSpace (ι × Ω) := F.optional
    -- `ω ↦ (t, ω)` embeds `(Ω, F t)` measurably, so each `X t` extends to `ι × Ω`
    have hemb (t : ι) : @MeasurableEmbedding _ _ (F t) F.optional (Prod.mk t : Ω → ι × Ω) :=
      @MeasurableEmbedding.mk _ _ (F t) F.optional _ (Prod.mk_right_injective t)
        (F.measurable_prodMk_optional t) fun A hA ↦
          singleton_prod ▸ F.measurableSet_optional_singleton_prod t hA
    choose f hf hfX using fun t ↦
      (hemb t).exists_stronglyMeasurable_extend (hX t) fun p ↦ ⟨X p.1 p.2⟩
    -- the extensions are glued along the slices `{t} × Ω`
    let P : IndexedPartition fun t : ι ↦ ({t} ×ˢ univ : Set (ι × Ω)) :=
      { eq_of_mem := fun hi hj ↦ hi.1.symm.trans hj.1
        some := fun t ↦ (t, Classical.arbitrary Ω)
        some_mem := fun _ ↦ ⟨rfl, trivial⟩
        index := Prod.fst
        mem_index := fun _ ↦ ⟨rfl, trivial⟩ }
    have hP : P.piecewise f = Function.uncurry X := by
      ext p
      rw [P.piecewise_apply]
      exact congrFun (hfX p.1) p.2
    rw [isStronglyOptional_iff, ← hP]
    exact P.stronglyMeasurable_piecewise
      (fun t ↦ F.measurableSet_optional_singleton_prod t .univ) hf

section Predictable

variable [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderClosedTopology ι]
  [SeparableSpace ι] {F : Filtration ι m}

/-- A predictable set is optional. -/
theorem _root_.MeasurableSet.optional_of_predictable {B : Set (ι × Ω)}
    (hB : MeasurableSet[F.predictable] B) : MeasurableSet[F.optional] B :=
  F.predictable_le_optional _ hB

/-- A predictable process is optional. -/
theorem IsStronglyPredictable.isStronglyOptional [TopologicalSpace E] {X : ι → Ω → E}
    (hX : IsStronglyPredictable F X) : IsStronglyOptional F X :=
  hX.mono F.predictable_le_optional

end Predictable

/-- For a stopping time `τ` and a variable `ξ` which is strongly measurable for the σ-algebra of
`τ`, the process equal to `ξ` on the graph of `τ` and to `0` elsewhere is optional. -/
theorem IsStoppingTime.isStronglyOptional_indicator_stochGraph [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] [SecondCountableTopology ι] [TopologicalSpace E] [Zero E] {F : Filtration ι m}
    {τ : Ω → WithTop ι} (hτ : IsStoppingTime F τ) {ξ : Ω → E}
    (hξ : StronglyMeasurable[hτ.measurableSpace] ξ) :
    IsStronglyOptional F fun t ω ↦ (stochGraph τ).indicator (fun p ↦ ξ p.2) (t, ω) := by
  let : MeasurableSpace (ι × Ω) := F.optional
  have hG : MeasurableSet (stochGraph τ) := hτ.measurableSet_optional_stochGraph
  -- on the graph, the projection on `Ω` is measurable for the σ-algebra of `τ`
  have hsnd : Measurable[_, hτ.measurableSpace] fun p : stochGraph τ ↦ p.val.2 := fun A hA ↦ by
    have h : MeasurableSet ((↑) ⁻¹' (stochGraph τ ∩ univ ×ˢ A) : Set (stochGraph τ)) :=
      measurable_subtypeVal (hτ.measurableSet_optional_stochGraph_inter hA)
    rwa [preimage_inter, Subtype.coe_preimage_self, univ_inter, univ_prod] at h
  refine isStronglyOptional_iff.2
    (stronglyMeasurable_of_restrict_of_restrict_compl hG ?_ ?_)
  · convert hξ.comp_measurable hsnd using 1
    exact funext fun p ↦ by
      rw [domRestrict_apply]
      exact indicator_of_mem p.property fun q : ι × Ω ↦ ξ q.2
  · convert stronglyMeasurable_const (b := (0 : E)) using 1
    exact funext fun p ↦ by
      rw [domRestrict_apply]
      exact indicator_of_notMem (notMem_of_mem_compl p.property) fun q : ι × Ω ↦ ξ q.2

section StoppedValue

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {F : Filtration ι m} {τ : Ω → WithTop ι}

/-- The value of an optional process at a stopping time `τ`, set to `0` where `τ` is infinite, is
strongly measurable for the σ-algebra of `τ`. -/
theorem IsStronglyOptional.stronglyMeasurable_indicator_stoppedValue [Nonempty ι]
    [TopologicalSpace E] [Zero E] {X : ι → Ω → E} (hX : IsStronglyOptional F X)
    (hτ : IsStoppingTime F τ) :
    StronglyMeasurable[hτ.measurableSpace] ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) :=
  stronglyMeasurable_indicator_comp_of_measurableSet
    (fun B hB ↦ snd_image_stochGraph_inter τ B ▸ hτ.measurableSet_snd_image_stochGraph_inter hB) hX

end StoppedValue

end MeasureTheory
