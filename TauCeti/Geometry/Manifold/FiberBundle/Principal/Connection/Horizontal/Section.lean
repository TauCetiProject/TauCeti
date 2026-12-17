/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Basic

/-!
# Horizontal local sections

Let `A` be a one-form on the charted total space `TauCeti.ManifoldTotalSpace G P` of a smooth
principal `G`-bundle `π : P → B`, with horizontal distribution `ker A`
(`TauCeti.PrincipalBundle.horizontalDistribution`). A **horizontal local section** over a set `U` of
the base (`TauCeti.PrincipalBundle.IsHorizontalSectionOn`) is a map `s : B → P`, smooth on `U`, with
`π (s b) = b` and with differential taking values in `ker A` at every point of `U`.

When `A` is a connection form (`TauCeti.PrincipalBundle.IsConnectionForm`), its horizontal
distribution is invariant under the right action, so the right translates `b ↦ s b · g` of a
horizontal local section over an open set are again horizontal local sections
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.op_smul`). Hence the trivialization
`TauCeti.PrincipalBundle.trivializationOfSection` determined by a horizontal local section is
parallel: its inverse maps every slice `U × {g}` to a horizontal local section
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.trivializationOfSection_symm`).

## Main definitions

* `TauCeti.PrincipalBundle.IsHorizontalSectionOn A s U`: `s` is a horizontal local section of `P`
  over `U`.

## Main results

* `TauCeti.PrincipalBundle.IsHorizontalSectionOn.op_smul`: the right translates of a horizontal
  local section are horizontal local sections.
* `TauCeti.PrincipalBundle.IsHorizontalSectionOn.trivializationOfSection_symm`: the trivialization
  determined by a horizontal local section maps every slice to a horizontal local section.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §9 (flat connections, locally the canonical flat connection of a product bundle).
-/

public section

noncomputable section

open Bundle Function Manifold MulOpposite Set
open scoped ContDiff Manifold
open TauCeti.ManifoldTotalSpace (proj)

namespace TauCeti.PrincipalBundle

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {B G : Type*}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P]
  [IsManifold IB ∞ B] [LieGroup IG ∞ G] [ContMDiffFiberBundle ∞ G P IB IG]
  {A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1}

/-- A **horizontal local section** of `P` over a set `U` of the base, for a one-form `A`: a map
`s : B → P`, smooth on `U`, with `π (s b) = b` for `b ∈ U`, whose differential at every point of `U`
takes values in the horizontal distribution `ker A`. Over an open set its right translates
`b ↦ s b · g` are horizontal local sections as well
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.op_smul`). -/
structure IsHorizontalSectionOn (A : SmoothForm (IB.prod IG) (ManifoldTotalSpace G P) EG 1)
    (s : B → ManifoldTotalSpace G P) (U : Set B) : Prop where
  contMDiffOn : ContMDiffOn IB (IB.prod IG) ∞ s U
  proj_apply : ∀ b ∈ U, proj G P (s b) = b
  mfderiv_mem : ∀ b ∈ U, ∀ v : TangentSpace IB b,
    mfderiv IB (IB.prod IG) s b v ∈ horizontalDistribution A (s b)

namespace IsHorizontalSectionOn

variable {s : B → ManifoldTotalSpace G P} {U : Set B}

/-- A horizontal local section over `U` is a horizontal local section over every subset of `U`. -/
theorem mono (hs : IsHorizontalSectionOn A s U) {V : Set B} (hVU : V ⊆ U) :
    IsHorizontalSectionOn A s V :=
  ⟨hs.contMDiffOn.mono hVU, fun b hb ↦ hs.proj_apply b (hVU hb),
    fun b hb ↦ hs.mfderiv_mem b (hVU hb)⟩

/-- A horizontal local section over an open set `U` is differentiable at every point of `U`. -/
theorem mdifferentiableAt (hs : IsHorizontalSectionOn A s U) (hU : IsOpen U) {b : B}
    (hb : b ∈ U) : MDifferentiableAt IB (IB.prod IG) s b :=
  (hs.contMDiffOn.contMDiffAt (hU.mem_nhds hb)).mdifferentiableAt (by simp)

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- **The right translates of a horizontal local section are horizontal.** If `s` is a horizontal
local section over an open set `U`, so is `b ↦ s b · g` for every `g`. -/
theorem op_smul (hs : IsHorizontalSectionOn A s U) (hA : IsConnectionForm A) (hU : IsOpen U)
    (g : G) : IsHorizontalSectionOn A (fun b ↦ op g • s b) U := by
  have hg : ContMDiff (IB.prod IG) (IB.prod IG) ∞ fun y : ManifoldTotalSpace G P ↦ op g • y :=
    contMDiff_const_smul (op g)
  refine ⟨hg.comp_contMDiffOn hs.contMDiffOn, fun b hb ↦ ?_, fun b hb v ↦ ?_⟩
  · rw [ManifoldTotalSpace.proj_smul, hs.proj_apply b hb]
  · rw [← comp_def (fun y : ManifoldTotalSpace G P ↦ op g • y) s, mfderiv_comp_apply b
      (hg.mdifferentiableAt (by simp)) (hs.mdifferentiableAt hU hb)]
    exact hA.mfderiv_op_smul_mem_horizontalDistribution g (hs.mfderiv_mem b hb v)

/-- **The trivialization of a horizontal local section is parallel.** If a section `σ` of `P` is a
horizontal local section over an open set `U`, the inverse of the trivialization
`TauCeti.PrincipalBundle.trivializationOfSection` that it determines maps every slice `U × {g}` to
a horizontal local section. -/
theorem trivializationOfSection_symm [IsTopologicalGroup G] {σ : ∀ b, P b}
    (hs : IsHorizontalSectionOn A (fun b ↦ ManifoldTotalSpace.homeomorph G P ⟨b, σ b⟩) U)
    (hA : IsConnectionForm A) (hU : IsOpen U)
    (hσ : ContinuousOn (fun b ↦ TotalSpace.mk' G b (σ b)) U) (g : G) :
    IsHorizontalSectionOn A (fun b ↦ ManifoldTotalSpace.homeomorph G P
      ((trivializationOfSection σ hU hσ).toOpenPartialHomeomorph.symm (b, g))) U := by
  simpa only [trivializationOfSection_symm_apply, ManifoldTotalSpace.smul_homeomorph] using
    hs.op_smul hA hU g

end IsHorizontalSectionOn

end TauCeti.PrincipalBundle
