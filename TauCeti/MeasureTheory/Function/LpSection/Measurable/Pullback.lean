/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import TauCeti.MeasureTheory.Function.LpSection.Measurable.Basic
public import TauCeti.Topology.VectorBundle.Pullback

/-!
# Measurability of pulled-back sections

Let `E → M` be a vector bundle and `f : N → M` a continuous map. A section `s` of `E` pulls back to
the section `y ↦ s (f y)` of the pullback bundle `f *ᵖ E`, whose fibre at `y` is `E (f y)`. If `f`
is quasi-measure-preserving from `ν` to `μ`, the pullback of a section that is a.e.-strongly
measurable for `μ` is a.e.-strongly measurable for `ν`
(`TauCeti.AEStronglyMeasurableSection.pullback`). If `f` is a measure-preserving measurable
embedding, the converse holds as well (`TauCeti.aestronglyMeasurableSection_pullback_iff`).
-/

public section

open Bundle MeasureTheory Measure Set

namespace TauCeti

variable {𝕜 M N F : Type*} [RCLike 𝕜] [TopologicalSpace M] [TopologicalSpace N]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : M → Type*} [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [MeasurableSpace M] [MeasurableSpace N] {μ : Measure M} {ν : Measure N} {s : ∀ x, E x}

/-- The pullback `y ↦ s (f y)` of an a.e.-strongly measurable section `s` along a continuous
quasi-measure-preserving map is an a.e.-strongly measurable section of the pullback bundle. -/
theorem AEStronglyMeasurableSection.pullback (hs : AEStronglyMeasurableSection 𝕜 F μ s)
    (f : C(N, M)) (hf : QuasiMeasurePreserving f ν μ) :
    AEStronglyMeasurableSection 𝕜 F (E := (f : N → M) *ᵖ E) ν (fun y ↦ s (f y)) := by
  -- The atlas charts of the pullback bundle are the pullbacks of the atlas charts `e` of `E`.
  refine .mk fun e' he' ↦ ?_
  obtain ⟨e, he, rfl⟩ := he'.out
  rw [Trivialization.pullback_baseSet]
  -- The coordinates in the pullback of `e` are those of `s` in `e`, composed with `f`. The fibre of
  -- the pullback bundle at `y` is `E (f y)` only after unfolding, so `rw` cannot be used here.
  exact ((hs.aestronglyMeasurable_continuousLinearMapAt e).comp_quasiMeasurePreserving
    (hf.restrict (mapsTo_preimage f e.baseSet))).congr (.of_forall fun y ↦
      (DFunLike.congr_fun (e.continuousLinearMapAt_pullback (𝕜 := 𝕜) f y) (s (f y))).symm)

/-- The pullback `y ↦ s (f y)` of a section `s` along a continuous measure-preserving measurable
embedding is a.e.-strongly measurable exactly when `s` is. -/
theorem aestronglyMeasurableSection_pullback_iff [OpensMeasurableSpace M] (f : C(N, M))
    (hf : MeasurableEmbedding f) (hψ : MeasurePreserving f ν μ) :
    AEStronglyMeasurableSection 𝕜 F (E := (f : N → M) *ᵖ E) ν (fun y ↦ s (f y)) ↔
      AEStronglyMeasurableSection 𝕜 F μ s := by
  refine ⟨fun h ↦ .mk fun e _ ↦ ?_, fun h ↦ h.pullback f hψ.quasiMeasurePreserving⟩
  have he := h.aestronglyMeasurable_continuousLinearMapAt (e.pullback f)
  rw [Trivialization.pullback_baseSet] at he
  rw [← (hψ.restrict_preimage e.open_baseSet.measurableSet).aestronglyMeasurable_comp_iff hf]
  -- As above, the fibre of the pullback bundle at `y` is `E (f y)` only after unfolding.
  exact he.congr (.of_forall fun y ↦
    DFunLike.congr_fun (e.continuousLinearMapAt_pullback (𝕜 := 𝕜) f y) (s (f y)))

end TauCeti
