/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Topology.FiberBundle.Principal.Section.Atlas

/-!
# Smooth principal bundles from local sections

Let `A` be a family of continuous local sections of a principal `G`-bundle `P`, one near each point
of the base (`TauCeti.PrincipalBundle.SectionAtlas`). The transition functions of the atlas
determined by `A` are the quotients of the sections, so `P` with this atlas is a `C^n` principal
bundle as soon as these quotients are `C^n`
(`TauCeti.PrincipalBundle.SectionAtlas.contMDiffFiberBundle`). The sections themselves are then
`C^n` (`TauCeti.PrincipalBundle.SectionAtlas.contMDiffOn_extendSection`).

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §5 (principal bundles from their transition functions).
-/

public section

open Bundle MulOpposite
open scoped Manifold ContDiff

namespace TauCeti.PrincipalBundle

variable {n : ℕ∞ω} {𝕜 B G : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  [IsTopologicalGroup G] [ContMDiffMul IG n G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

namespace SectionAtlas

variable (A : SectionAtlas G P)

/-- **Smooth principal bundles from local sections.** If the quotients of the sections of `A` are
`C^n` on the overlaps of their base sets, then `P`, with the atlas determined by `A`, is a `C^n`
fibre bundle. -/
theorem contMDiffFiberBundle
    (h : ∀ x x', ContMDiffOn IB IG n
      (fun b ↦ division G (A.extendSection x' b) (A.extendSection x b))
      (A.baseSet x ∩ A.baseSet x')) :
    letI := A.fiberBundle
    ContMDiffFiberBundle n G P IB IG := by
  -- The division map is that of the given bundle, so the transition functions are computed before
  -- the new `FiberBundle` instance shadows the given one.
  have key (x x' : B) : ContMDiffOn IB IG n (fun b ↦ (A.trivAt x).coordChange (A.trivAt x') b 1)
      ((A.trivAt x).baseSet ∩ (A.trivAt x').baseSet) := by
    rw [baseSet_trivAt, baseSet_trivAt]
    exact (h x x').congr fun b hb ↦ by
      rw [A.coordChange_trivAt hb.1 hb.2, A.extendSection_of_mem hb.1, A.extendSection_of_mem hb.2]
  have hA (e : Trivialization G (π G P)) := A.memTrivializationAtlas_fiberBundle_iff (e := e)
  have hP := A.principalBundle
  let := A.fiberBundle
  refine (contMDiffFiberBundle_iff n G IB IG P).2 fun e e' he he' ↦ ?_
  obtain ⟨x, rfl⟩ := (hA e).1 he
  obtain ⟨x', rfl⟩ := (hA e').1 he'
  exact key x x'

omit [ContMDiffMul IG n G] in
/-- The sections of `A` are `C^n` over their base sets, when `P` with the atlas determined by `A` is
a `C^n` fibre bundle: in the trivialization which it determines, a section is constant. -/
theorem contMDiffOn_extendSection
    (hA : letI := A.fiberBundle; ContMDiffFiberBundle n G P IB IG) (x : B) :
    letI := A.fiberBundle
    ContMDiffOn IB (IB.prod IG) n
      (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, A.extendSection x b⟩) (A.baseSet x) := by
  have key (b : B) (hb : b ∈ A.baseSet x) : TotalSpace.mk' G b (A.extendSection x b) =
      (A.trivAt x).toOpenPartialHomeomorph.symm (b, 1) := by
    rw [A.trivAt_symm_apply hb, op_one, one_smul, A.extendSection_of_mem hb]
  have hmem := A.memTrivializationAtlas_fiberBundle_iff.2 ⟨x, rfl⟩
  have hU := A.baseSet_trivAt x
  -- `A.trivAt x` refers to the given bundle, which the new `FiberBundle` instance shadows.
  generalize A.trivAt x = t at key hmem hU
  let := A.fiberBundle
  refine ((ManifoldTotalSpace.contMDiffOn_trivialization_symm t).comp
    (contMDiffOn_id.prodMk (contMDiffOn_const (c := (1 : G))))
    fun b hb ↦ t.mem_target.2 (hU.ge hb)).congr fun b hb ↦ ?_
  exact congrArg (ManifoldTotalSpace.homeomorph G P) (key b hb)

end SectionAtlas

end TauCeti.PrincipalBundle
