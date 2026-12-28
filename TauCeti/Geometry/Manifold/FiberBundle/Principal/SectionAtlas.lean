/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Topology.FiberBundle.Principal.SectionAtlas

/-!
# Smooth principal bundles from local sections

Let `A` be a family of continuous local sections of a principal `G`-bundle `P`, one near each point
of the base (`TauCeti.PrincipalBundle.SectionAtlas`). The transition functions of the atlas
determined by `A` are the quotients of the sections, so `P` with this atlas is a `C^n` principal
bundle as soon as these quotients are `C^n`
(`TauCeti.PrincipalBundle.SectionAtlas.contMDiffFiberBundle`).

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §5 (principal bundles from their transition functions).
-/

public section

open Bundle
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

/-- **Smooth principal bundles from local sections.** If the quotients of the sections of `A` are
`C^n` on the overlaps of their base sets, then `P`, with the atlas determined by `A`, is a `C^n`
fibre bundle. -/
theorem SectionAtlas.contMDiffFiberBundle (A : SectionAtlas G P)
    (h : ∀ x x', ContMDiffOn IB IG n (fun b ↦ division G (A.sectionAt x' b) (A.sectionAt x b))
      (A.baseSet x ∩ A.baseSet x')) :
    letI := A.fiberBundle
    ContMDiffFiberBundle n G P IB IG := by
  -- The division map is that of the given bundle, so the transition functions are computed before
  -- the new `FiberBundle` instance shadows the given one.
  have key (x x' : B) : ContMDiffOn IB IG n (fun b ↦ (A.trivAt x).coordChange (A.trivAt x') b 1)
      ((A.trivAt x).baseSet ∩ (A.trivAt x').baseSet) := by
    simpa only [coordChange_trivAt, baseSet_trivAt] using h x x'
  have hP := A.principalBundle
  let := A.fiberBundle
  refine (contMDiffFiberBundle_iff n G IB IG P).2 fun e e' he he' ↦ ?_
  obtain ⟨x, rfl⟩ := he.out
  obtain ⟨x', rfl⟩ := he'.out
  exact key x x'

end TauCeti.PrincipalBundle
