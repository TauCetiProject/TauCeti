/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle

/-!
# Sections of subbundles spanned by smooth local frames

Let `V` be a family of subspaces of the fibres of a `C^n` vector bundle `E` with `C^n` local frames
of a fixed finite size near every point (`TauCeti.HasLocalContMDiffSubbundleFrames`), so that `V`,
with the subspace topology, is a `C^n` subbundle of `E`. This file relates the `C^n` sections of `V`
to those of `E`. The fibrewise inclusions `V x → E x` form a `C^n` section of the Hom bundle
(`TauCeti.HasLocalContMDiffSubbundleFrames.inclusionHom`), which maps `C^n` sections of `V`
injectively to `C^n` sections of `E` with values in `V`. Conversely, every `C^n` section of `E`
with values in `V` is a `C^n` section of `V`
(`TauCeti.HasLocalContMDiffSubbundleFrames.mkSection`), and the two operations are inverse to each
other.

## Main definitions

* `TauCeti.HasLocalContMDiffSubbundleFrames.inclusionHom`: the inclusion `V →L[𝕜] E`, a `C^n`
  section of the Hom bundle.
* `TauCeti.HasLocalContMDiffSubbundleFrames.mkSection`: a `C^n` section of `E` with values in `V`,
  as a `C^n` section of `V`.

## Main results

* `TauCeti.HasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_injective`: the inclusion is
  injective on sections.
* `TauCeti.HasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_mkSection`,
  `TauCeti.HasLocalContMDiffSubbundleFrames.mkSection_clmApply_inclusionHom`: the two operations are
  inverse to each other.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.HasLocalContMDiffSubbundleFrames

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] {n : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle 𝕜 F E]
  [ContMDiffVectorBundle n F E IB] {ι : Type*} [Fintype ι] {V : Π x, Submodule 𝕜 (E x)}
  (hV : HasLocalContMDiffSubbundleFrames IB n F ι V)

section Inclusion

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]

/-- The fibrewise inclusions `(V x).subtypeL : V x →L[𝕜] E x` of a subbundle given by `C^n` local
frames, as a `C^n` section of the Hom bundle from `V` to `E`. -/
def inclusionHom : letI := subbundleTopology F (F' := ι → 𝕜) V
    letI := hV.fiberBundle; letI := hV.vectorBundle
    Cₛ^n⟮IB; (ι → 𝕜) →L[𝕜] F, fun x ↦ V x →L[𝕜] E x⟯ :=
  have : CompleteSpace 𝕜 := by let := IsRCLikeNormedField.rclike 𝕜; infer_instance
  letI := subbundleTopology F (F' := ι → 𝕜) V
  letI := hV.fiberBundle; letI := hV.vectorBundle
  have := hV.contMDiffVectorBundle
  ⟨fun x ↦ (V x).subtypeL, (contMDiff_hom_bundle_iff _).2 hV.contMDiff_totalSpace_inclusion⟩

@[simp]
theorem inclusionHom_apply (x : B) :
    letI := subbundleTopology F (F' := ι → 𝕜) V
    letI := hV.fiberBundle; letI := hV.vectorBundle
    hV.inclusionHom x = (V x).subtypeL := (rfl)

/-- The image of a section of `V` under the inclusion takes values in `V`. -/
theorem clmApply_inclusionHom_mem :
    letI := subbundleTopology F (F' := ι → 𝕜) V
    letI := hV.fiberBundle; letI := hV.vectorBundle
    ∀ (a : Cₛ^n⟮IB; ι → 𝕜, fun x ↦ V x⟯) (x : B), hV.inclusionHom.clmApply a x ∈ V x := by
  intro a x
  simp

/-- The inclusion of a subbundle is injective on sections. -/
theorem clmApply_inclusionHom_injective :
    letI := subbundleTopology F (F' := ι → 𝕜) V
    letI := hV.fiberBundle; letI := hV.vectorBundle
    Function.Injective hV.inclusionHom.clmApply := by
  let := subbundleTopology F (F' := ι → 𝕜) V
  let := hV.fiberBundle; let := hV.vectorBundle
  intro a b hab
  ext1 x
  simpa using congr($hab x)

end Inclusion

/-- A `C^n` section of `E` taking values in a subbundle `V` given by `C^n` local frames, as a `C^n`
section of `V`. -/
def mkSection (s : Cₛ^n⟮IB; F, E⟯) (hs : ∀ x, s x ∈ V x) :
    letI := subbundleTopology F (F' := ι → 𝕜) V
    letI := hV.fiberBundle; letI := hV.vectorBundle
    Cₛ^n⟮IB; ι → 𝕜, fun x ↦ V x⟯ :=
  letI := subbundleTopology F (F' := ι → 𝕜) V
  letI := hV.fiberBundle; letI := hV.vectorBundle
  ⟨fun x ↦ ⟨s x, hs x⟩, hV.contMDiff_totalSpace_mk (b := id) le_rfl s.contMDiff hs⟩

@[simp]
theorem coe_mkSection_apply (s : Cₛ^n⟮IB; F, E⟯) (hs : ∀ x, s x ∈ V x) (x : B) :
    letI := subbundleTopology F (F' := ι → 𝕜) V
    letI := hV.fiberBundle; letI := hV.vectorBundle
    (hV.mkSection s hs x : E x) = s x := (rfl)

section Inclusion

variable [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul 𝕜 (E x)]

@[simp]
theorem clmApply_inclusionHom_mkSection (s : Cₛ^n⟮IB; F, E⟯) (hs : ∀ x, s x ∈ V x) :
    letI := subbundleTopology F (F' := ι → 𝕜) V
    letI := hV.fiberBundle; letI := hV.vectorBundle
    hV.inclusionHom.clmApply (hV.mkSection s hs) = s := by
  ext x
  simp

@[simp]
theorem mkSection_clmApply_inclusionHom :
    letI := subbundleTopology F (F' := ι → 𝕜) V
    letI := hV.fiberBundle; letI := hV.vectorBundle
    ∀ (a : Cₛ^n⟮IB; ι → 𝕜, fun x ↦ V x⟯) (h : ∀ x, hV.inclusionHom.clmApply a x ∈ V x),
      hV.mkSection (hV.inclusionHom.clmApply a) h = a := by
  intro a h
  exact hV.clmApply_inclusionHom_injective (by simp)

end Inclusion

end TauCeti.HasLocalContMDiffSubbundleFrames
