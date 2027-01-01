/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Topology.FiberBundle.Principal.Section.Atlas
import TauCeti.Geometry.Manifold.FiberBundle.Principal.SmoothOfComp
import TauCeti.Geometry.Manifold.Immersion.Basic

/-!
# Smooth principal bundles from local sections

Let `A` be a family of continuous local sections of a principal `G`-bundle `P`, one near each point
of the base (`TauCeti.PrincipalBundle.SectionAtlas`). The transition functions of the atlas
determined by `A` are the quotients of the sections, so `P` with this atlas is a `C^n` principal
bundle as soon as these quotients are `C^n`
(`TauCeti.PrincipalBundle.SectionAtlas.contMDiffFiberBundle`). The sections themselves are then
`C^n` (`TauCeti.PrincipalBundle.SectionAtlas.contMDiffOn_extendSection`).

Let `φ : Q → P` be a map of fibres from a principal `H`-bundle to a `C^n` principal `G`-bundle,
equivariant along a map `ψ : H → G`, and let `A` be a family of local sections of `Q` whose images
under `φ` are `C^n`. If `ψ` is `C^n`, then `φ` is `C^n` for the atlas determined by `A`
(`TauCeti.PrincipalBundle.SectionAtlas.contMDiff_fiberwiseMap_of_equivariant`). The quotients of the
images are the images under `ψ` of the quotients of the sections, so if `ψ` is a `C^n` immersion,
then `Q` with this atlas is a `C^n` principal bundle
(`TauCeti.PrincipalBundle.SectionAtlas.contMDiffFiberBundle_of_equivariant`). This applies to
reductions of the structure group of `P` to a Lie subgroup.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §5 (principal bundles from their transition functions).
-/

public section

open Bundle Manifold MulOpposite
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

omit [ChartedSpace HG G] in
/-- Over its base set, a section of `A` is the preferred section of `P` with the atlas determined by
`A`: in the trivialization which it determines, it has constant coordinate `1`. -/
theorem eqOn_extendSection_preferredSection (x : B) :
    letI := A.fiberBundle
    Set.EqOn (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, A.extendSection x b⟩)
      (preferredSection G P x) (A.baseSet x) := by
  have key (b : B) (hb : b ∈ A.baseSet x) : TotalSpace.mk' G b (A.extendSection x b) =
      (A.trivAt x).toOpenPartialHomeomorph.symm (b, 1) := by
    rw [A.trivAt_symm_apply hb, op_one, one_smul, A.extendSection_of_mem hb]
  have hU := A.baseSet_trivAt x
  have ht := A.trivializationAt_fiberBundle x
  -- `A.trivAt x` refers to the given bundle, which the new `FiberBundle` instance shadows.
  generalize A.trivAt x = t at key hU ht
  let := A.fiberBundle
  subst ht
  rw [← hU] at key ⊢
  exact fun b hb ↦
    (congrArg (ManifoldTotalSpace.homeomorph G P)
      ((key b hb).trans (homeomorph_symm_preferredSection hb).symm)).trans
        (Homeomorph.apply_symm_apply _ _)

omit [ContMDiffMul IG n G] in
/-- The sections of `A` are `C^n` over their base sets, when `P` with the atlas determined by `A` is
a `C^n` fibre bundle: in the trivialization which it determines, a section is constant. -/
theorem contMDiffOn_extendSection
    (hA : letI := A.fiberBundle; ContMDiffFiberBundle n G P IB IG) (x : B) :
    letI := A.fiberBundle
    ContMDiffOn IB (IB.prod IG) n
      (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, A.extendSection x b⟩) (A.baseSet x) := by
  have hx := A.eqOn_extendSection_preferredSection x
  have hU := (congrArg Trivialization.baseSet (A.trivializationAt_fiberBundle x)).trans
    (A.baseSet_trivAt x)
  let := A.fiberBundle
  exact ((contMDiffOn_preferredSection x).mono hU.ge).congr hx

omit [ContMDiffMul IG n G] in
/-- The section of `A` chosen at `x` is `C^n` at `x` for the atlas determined by `A`, for every `n`.
The bundle need not be `C^n`. -/
theorem contMDiffAt_extendSection (x : B) :
    letI := A.fiberBundle
    ContMDiffAt IB (IB.prod IG) n
      (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, A.extendSection x b⟩) x := by
  have hx := A.eqOn_extendSection_preferredSection x
  let := A.fiberBundle
  exact (contMDiffAt_preferredSection x).congr_of_eventuallyEq
    (hx.eventuallyEq_of_mem ((A.isOpen_baseSet x).mem_nhds (A.mem_baseSet x)))

section Equivariant

variable {n : ℕ∞ω} {𝕜 B G H : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] {HB : Type*} [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners 𝕜 EG HG} [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace 𝕜 EH] {HH : Type*} [TopologicalSpace HH]
  {IH : ModelWithCorners 𝕜 EH HH} [Group H] [TopologicalSpace H] [ChartedSpace HH H]
  [IsTopologicalGroup H]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
  (A : SectionAtlas H Q) {ψ : H → G} {φ : ∀ b, Q b → P b}
  (hφ : ∀ b (q : Q b) (h : H), φ b (op h • q) = op (ψ h) • φ b q)
  (hA : ∀ x, ContMDiffOn IB (IB.prod IG) n
    (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, φ b (A.extendSection x b)⟩) (A.baseSet x))

include hφ hA

/-- **Smooth principal bundles from local sections with smooth images.** Let `φ : Q → P` be
equivariant along a `C^n` immersion `ψ : H → G`. If `φ` carries the local sections of `A` to `C^n`
sections of `P`, then `Q`, with the atlas determined by `A`, is a `C^n` fibre bundle. -/
theorem contMDiffFiberBundle_of_equivariant [LieGroup IG n G] [ContMDiffMul IH n H]
    (hψ : IsImmersion IH IG n ψ) :
    letI := A.fiberBundle
    ContMDiffFiberBundle n H Q IB IH :=
  -- The quotients of the sections are continuous, so their smoothness is tested in `G`.
  A.contMDiffFiberBundle fun x x' ↦ (ContMDiffOn.iff_comp_isImmersion hψ).2
    ⟨((A.continuousOn_extendSection x').mono Set.inter_subset_right).division
      ((A.continuousOn_extendSection x).mono Set.inter_subset_left),
    (((hA x').mono Set.inter_subset_right).division ((hA x).mono Set.inter_subset_left)).congr
      fun b _ ↦ map_division (hφ b) _ _⟩

/-- **Smoothness of an equivariant map which is smooth on the sections of an atlas.** Let
`φ : Q → P` be equivariant along a `C^n` map `ψ : H → G`. If `φ` carries the local sections of
`A` to `C^n` sections of `P`, then `φ` is `C^n` for the atlas determined by `A`. -/
theorem contMDiff_fiberwiseMap_of_equivariant [ContMDiffMul IG n G] [LieGroup IH n H]
    (hψ : ContMDiff IH IG n ψ) :
    letI := A.fiberBundle
    ContMDiff (IB.prod IH) (IB.prod IG) n
      (ManifoldTotalSpace.fiberwiseMap (F := H) (F' := G) φ) := by
  have hσ := A.contMDiffAt_extendSection (n := n) (IB := IB) (IG := IH)
  have hQ := A.principalBundle
  let := A.fiberBundle
  exact contMDiff_fiberwiseMap_of_forall_exists_section hψ hφ fun b₀ ↦
    ⟨A.extendSection b₀, hσ b₀,
      (hA b₀).contMDiffAt ((A.isOpen_baseSet b₀).mem_nhds (A.mem_baseSet b₀))⟩

end Equivariant

end SectionAtlas

end TauCeti.PrincipalBundle
