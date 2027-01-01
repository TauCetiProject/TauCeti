/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Section
public import TauCeti.Topology.VectorBundle.Associated.Basic

/-!
# Bundled smooth sections of associated vector bundles as equivariant functions

For a `C^n` linear action of `G` on `F`, the bundled `C^n` sections `Cₛ^n⟮IB; F, P ×_G F⟯` of the
associated vector bundle correspond to the `C^n` functions `u` on the charted total space of `P`
with `u(y · g) = g⁻¹ • u(y)`. This restates the dictionary of
`TauCeti.Geometry.Manifold.FiberBundle.Associated.Section`, which uses the charts through the fibre
on the total space of the associated bundle, for Mathlib's type of sections of a vector bundle.

## Main results

* `ContMDiffSection.contMDiff_sectionFunction`: the representing function of a bundled `C^n`
  section is `C^n`.
* `ContMDiffSection.mdifferentiable_sectionFunction`: for `n ≥ 1` it is differentiable, already for
  a `C^1` action.
* `ContMDiff.exists_contMDiffSection_sectionFunction_eq`: every `C^n` equivariant function
  represents a bundled `C^n` section.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*,
  Springer, 1993, §10.12 (sections of associated bundles).
-/

public section

open Bundle MulOpposite
open scoped ContDiff Manifold

namespace TauCeti.AssociatedBundle

variable {n : ℕ∞ω} {𝕜 B G F : Type*} [NontriviallyNormedField 𝕜]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace 𝕜 EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [DistribMulAction G F] [ContinuousSMul G F]

section

variable [LieGroup IG n G] [ContMDiffSMul IG 𝓘(𝕜, F) n G F]

/-- The representing function of a bundled `C^n` section of an associated vector bundle is `C^n` on
the charted total space. -/
theorem _root_.ContMDiffSection.contMDiff_sectionFunction
    (σ : Cₛ^n⟮IB; F, AssociatedBundle G P F⟯) :
    ContMDiff (IB.prod IG) 𝓘(𝕜, F) n fun y : ManifoldTotalSpace G P ↦
      sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y) :=
  AssociatedBundle.contMDiff_sectionFunction (IB := IB) (IG := IG) (IF := 𝓘(𝕜, F)) (n := n) σ
    ((ManifoldTotalSpace.contMDiff_homeomorph n F (AssociatedBundle G P F) IB).comp σ.contMDiff)

/-- A `C^n` function `u` on the charted total space with `u(y · g) = g⁻¹ • u(y)` is the
representing function of a bundled `C^n` section of the associated vector bundle. -/
theorem _root_.ContMDiff.exists_contMDiffSection_sectionFunction_eq
    {u : ManifoldTotalSpace G P → F}
    (hu : ContMDiff (IB.prod IG) 𝓘(𝕜, F) n u)
    (hug : ∀ (y : ManifoldTotalSpace G P) (g : G), u (op g • y) = g⁻¹ • u y) :
    ∃ σ : Cₛ^n⟮IB; F, AssociatedBundle G P F⟯,
      ∀ y, sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y) = u y := by
  have hug' (b : B) (p : P b) (g : G) :
      u (ManifoldTotalSpace.homeomorph G P ⟨b, op g • p⟩) =
        g⁻¹ • u (ManifoldTotalSpace.homeomorph G P ⟨b, p⟩) :=
    (congrArg u (ManifoldTotalSpace.smul_homeomorph (op g) ⟨b, p⟩)).symm.trans (hug _ g)
  let e := contMDiffSectionEquiv (n := n) (IB := IB) (IG := IG) (IF := 𝓘(𝕜, F)) (G := G) (F := F)
    (P := P)
  let s := e.symm ⟨u, hu, hug'⟩
  have hs : ContMDiff IB (IB.prod 𝓘(𝕜, F)) n fun b ↦ TotalSpace.mk' F b (s.val b) :=
    ((ManifoldTotalSpace.contMDiff_homeomorph_symm n F (AssociatedBundle G P F) IB).comp
      s.property).congr fun b ↦
        ((ManifoldTotalSpace.homeomorph F (AssociatedBundle G P F)).symm_apply_apply _).symm
  refine ⟨⟨s.val, hs⟩, fun y ↦ ?_⟩
  exact (contMDiffSectionEquiv_apply (n := n) (IB := IB) (IG := IG) (IF := 𝓘(𝕜, F)) s y).symm.trans
    (congrFun (congrArg Subtype.val (e.apply_symm_apply ⟨u, hu, hug'⟩)) y)

end

/-- For a `C^1` action, the representing function of a bundled `C^n` section with `n ≥ 1` is
differentiable on the charted total space. -/
theorem _root_.ContMDiffSection.mdifferentiable_sectionFunction [LieGroup IG 1 G]
    [ContMDiffSMul IG 𝓘(𝕜, F) 1 G F] (σ : Cₛ^n⟮IB; F, AssociatedBundle G P F⟯) (hn : 1 ≤ n) :
    MDifferentiable (IB.prod IG) 𝓘(𝕜, F) fun y : ManifoldTotalSpace G P ↦
      sectionFunction σ ((ManifoldTotalSpace.homeomorph G P).symm y) :=
  (ContMDiffSection.contMDiff_sectionFunction (n := 1) ⟨σ, σ.contMDiff.of_le hn⟩).mdifferentiable
    one_ne_zero

end TauCeti.AssociatedBundle
