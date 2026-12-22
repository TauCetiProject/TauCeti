/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Filtration.Optional
import Mathlib.MeasureTheory.Function.Piecewise
import TauCeti.Probability.Process.StoppedValue

/-!
# Optional processes

A process `X : ι → Ω → E` is optional for a filtration `F`, written
`MeasureTheory.IsStronglyOptional F X`, if `(t, ω) ↦ X t ω` is strongly measurable for the optional
σ-algebra `F.optional`. Through `MeasureTheory.isStronglyOptional_iff`, sums, products,
compositions with continuous maps and pointwise limits of optional processes are optional by the
corresponding facts on strongly measurable functions.

Predictable processes are optional
(`MeasureTheory.IsStronglyPredictable.isStronglyOptional`), and so are strongly adapted càdlàg
processes (`MeasureTheory.StronglyAdapted.stronglyMeasurable_optional_of_isCadlag`, again through
`MeasureTheory.isStronglyOptional_iff`). Optional processes are strongly progressive
(`MeasureTheory.IsStronglyOptional.isStronglyProgressive`) and strongly adapted
(`MeasureTheory.IsStronglyOptional.stronglyAdapted`). When time is countable, the optional
processes are exactly the strongly adapted ones, for values in any topological space
(`MeasureTheory.isStronglyOptional_iff_stronglyAdapted`).

For a stopping time `τ`, the event that `τ` is finite and `(τ ω, ω) ∈ B` is known at `τ` when
the set `B` is progressive
(`MeasureTheory.IsStoppingTime.measurableSet_snd_stochGraph_inter_of_progressive`), in particular
when `B` is optional (`MeasureTheory.IsStoppingTime.measurableSet_snd_stochGraph_inter`).
Consequently the value at `τ` of an optional process, set to `0` where `τ` is infinite, is strongly
measurable for the σ-algebra of `τ`
(`MeasureTheory.IsStronglyOptional.stronglyMeasurable_indicator_stoppedValue`), for values in an
arbitrary topological space with a zero. The filtration need be neither complete nor right
continuous.

## References

* C. Dellacherie and P.-A. Meyer, *Probabilities and Potential*, Chapter IV.
* M. Métivier, *Semimartingales: a Course on Stochastic Processes*, §3 and §5.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Chapter 3.

## Provenance

The definition `MeasureTheory.IsStronglyOptional` and the declarations
`MeasurableSet.optional_of_predictable`,
`MeasureTheory.IsStronglyPredictable.isStronglyOptional`,
`MeasureTheory.IsStronglyOptional.isStronglyProgressive`,
`MeasureTheory.IsStoppingTime.measurableSet_snd_stochGraph_inter` and
`MeasureTheory.IsStronglyOptional.stronglyMeasurable_indicator_stoppedValue` are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0: file
`BrownianMotion/GeneralTheory/Optional.lean` by Rémy Degenne.
-/

public section

open Set TopologicalSpace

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

section StoppedValue

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {F : Filtration ι m} {τ : Ω → WithTop ι}

/-- For an optional set `B` and a stopping time `τ`, the projection on `Ω` of the part of the graph
of `τ` in `B`, that is the event that `τ` is finite and `(τ ω, ω) ∈ B`, is known at `τ`. -/
theorem IsStoppingTime.measurableSet_snd_stochGraph_inter (hτ : IsStoppingTime F τ)
    {B : Set (ι × Ω)} (hB : MeasurableSet[F.optional] B) :
    MeasurableSet[hτ.measurableSpace] (Prod.snd '' (stochGraph τ ∩ B)) := by
  borelize ι
  exact hτ.measurableSet_snd_stochGraph_inter_of_progressive (F.optional_le_progressive _ hB)

/-- The value of an optional process at a stopping time `τ`, set to `0` where `τ` is infinite, is
strongly measurable for the σ-algebra of `τ`. -/
theorem IsStronglyOptional.stronglyMeasurable_indicator_stoppedValue [Nonempty ι]
    [TopologicalSpace E] [Zero E] {X : ι → Ω → E} (hX : IsStronglyOptional F X)
    (hτ : IsStoppingTime F τ) :
    StronglyMeasurable[hτ.measurableSpace] ({ω | τ ω ≠ ⊤}.indicator (stoppedValue X τ)) :=
  stronglyMeasurable_indicator_comp_of_measurableSet
    (fun B hB ↦ snd_image_stochGraph_inter τ B ▸ hτ.measurableSet_snd_stochGraph_inter hB) hX

end StoppedValue

end MeasureTheory
