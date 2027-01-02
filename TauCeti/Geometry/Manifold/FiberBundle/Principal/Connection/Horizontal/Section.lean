/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Basic
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Connection.Horizontal.Map
import TauCeti.Geometry.Manifold.Topology

/-!
# Horizontal local sections

Let `A` be a one-form on the charted total space `TauCeti.ManifoldTotalSpace G P` of a smooth
principal `G`-bundle `π : P → B`, with horizontal distribution `ker A`
(`TauCeti.PrincipalBundle.horizontalDistribution`). A **horizontal local section** over a set `U` of
the base (`TauCeti.PrincipalBundle.IsHorizontalSectionOn`) is a map `s : B → P`, smooth on `U`, with
`π (s b) = b` and with differential taking values in `ker A` at every point of `U`. The differential
is the one of `s` as a map on `B`, not the one within `U`. By convention it is `0` at a point where
`s` is not differentiable, and the condition is then empty there. So the definition is meant for
open `U`, where the smoothness on `U` makes `s` differentiable at every point of `U`
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.mdifferentiableAt`).

When `A` is a connection form (`TauCeti.PrincipalBundle.IsConnectionForm`), its horizontal
distribution is invariant under the right action, so the right translates `b ↦ s b · g` of a
horizontal local section over an open set are again horizontal local sections
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.op_smul`). Hence the trivialization
`TauCeti.PrincipalBundle.trivializationOfSection` determined by a horizontal local section is
parallel: its inverse maps every slice `U × {g}` to a horizontal local section
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.trivializationOfSection_symm`). A smooth map `f` of
the total space covering the identity of the base pushes the horizontal local sections of `f^* A`
forward to horizontal local sections of `A`
(`TauCeti.PrincipalBundle.IsHorizontalSectionOn.comp_of_mpullback`).
For a connection form, a differentiable function constant along a horizontal local section `s`
on an open set has zero derivative on horizontal vectors at the points of `s`. Each such vector
is the image under `ds` of its projection to the base
(`TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_apply_eq_zero_of_isHorizontalSectionOn`).

## Main definitions

* `TauCeti.PrincipalBundle.IsHorizontalSectionOn A s U`: `s` is a horizontal local section of `P`
  over `U`.

## Main results

For the following results, take the domains of the sections to be open and assume `A` is a
connection form. The pullback result also holds for an arbitrary one-form.

* `TauCeti.PrincipalBundle.IsHorizontalSectionOn.op_smul`: the right translates of a horizontal
  local section are horizontal local sections.
* `TauCeti.PrincipalBundle.IsHorizontalSectionOn.comp_of_mpullback`: a smooth map of the total space
  over the identity sends horizontal sections of the pulled back form to those of the form.
* `TauCeti.PrincipalBundle.IsHorizontalSectionOn.trivializationOfSection_symm`: the trivialization
  determined by a horizontal local section maps every slice to a horizontal local section.
* `TauCeti.PrincipalBundle.IsConnectionForm.mfderiv_apply_eq_zero_of_isHorizontalSectionOn`: a
  differentiable function constant along a horizontal section has zero derivative on horizontal
  vectors there.
* `TauCeti.PrincipalBundle.IsConnectionForm.eqOn_of_isHorizontalSectionOn`: two horizontal local
  sections of a connection form agreeing at a point of a preconnected open set in their common
  domain agree throughout that set.
* `TauCeti.PrincipalBundle.IsHorizontalSectionOn.eventuallyEq_of_apply_eq`: two horizontal local
  sections of a connection form agreeing at a common point agree near it.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter II, §9 (flat connections, locally the canonical flat connection of a product bundle).
-/

public section

noncomputable section

open Bundle Filter Function Manifold MulOpposite Set
open scoped ContDiff Manifold Topology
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
takes values in the horizontal distribution `ker A`. The differential is `mfderiv` on `B`, which is
`0` where `s` is not differentiable, so the last condition is meant for open `U`, over which `s` is
differentiable at every point. If `A` is a connection form on a principal bundle and `U` is open,
the right translates `b ↦ s b · g` are horizontal local sections as well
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

/-- **Pushing a horizontal local section forward.** Let `f` be a smooth map of the total space
covering the identity of the base. If `s` is a horizontal local section over an open set `U` for
the pulled back form `f^* A`, then `f ∘ s` is a horizontal local section over `U` for `A`. -/
theorem comp_of_mpullback {f : ManifoldTotalSpace G P → ManifoldTotalSpace G P}
    (hf : ContMDiff (IB.prod IG) (IB.prod IG) ∞ f) (hfp : ∀ x, proj G P (f x) = proj G P x)
    (hs : IsHorizontalSectionOn (SmoothForm.mpullback f hf A) s U) (hU : IsOpen U) :
    IsHorizontalSectionOn A (f ∘ s) U := by
  refine ⟨hf.comp_contMDiffOn hs.contMDiffOn, fun b hb ↦ ?_, fun b hb v ↦ ?_⟩
  · rw [comp_apply, hfp, hs.proj_apply b hb]
  · have h := hs.mfderiv_mem b hb v
    rw [mem_horizontalDistribution, SmoothForm.mpullback_apply_one] at h
    rwa [mem_horizontalDistribution, mfderiv_comp_apply b (hf.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt hU hb)]

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- If `s` is a horizontal local section of a connection form over an open set `U`, so is
its right translate `b ↦ s b · g` for every `g`. -/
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
horizontal section for a connection form over an open set `U`, the inverse of the trivialization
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

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

namespace IsConnectionForm

/-- **Functions constant along a horizontal section are horizontally constant.** If a
differentiable function `F` on the total space is constant near `b` along a horizontal local
section `s` of a connection form over an open set containing `b`, its derivative at `s b` vanishes
on every horizontal vector. Such a vector is the image under `ds` of its projection to the base. -/
theorem mfderiv_apply_eq_zero_of_isHorizontalSectionOn (hA : IsConnectionForm A)
    {s : B → ManifoldTotalSpace G P} {V : Set B} (hs : IsHorizontalSectionOn A s V) (hV : IsOpen V)
    {b : B} (hb : b ∈ V)
    {F : ManifoldTotalSpace G P → EG} (hF : MDifferentiableAt (IB.prod IG) 𝓘(ℝ, EG) F (s b))
    {c : EG} (hc : (fun b' ↦ F (s b')) =ᶠ[𝓝 b] fun _ ↦ c) {w : TangentSpace (IB.prod IG) (s b)}
    (hw : w ∈ horizontalDistribution A (s b)) :
    mfderiv (IB.prod IG) 𝓘(ℝ, EG) F (s b) w = 0 := by
  have hsd := hs.mdifferentiableAt hV hb
  -- The horizontal vector `w` is tangent to `s`.
  have hprojs : mfderiv (IB.prod IG) IB (proj G P) (s b)
      (mfderiv IB (IB.prod IG) s b (mfderiv (IB.prod IG) IB (proj G P) (s b) w)) =
      mfderiv (IB.prod IG) IB (proj G P) (s b) w := by
    have hid : (proj G P ∘ s) =ᶠ[𝓝 b] id := by
      filter_upwards [hV.mem_nhds hb] with b' hb'
      exact hs.proj_apply b' hb'
    have hcomp := mfderiv_comp_apply b (ManifoldTotalSpace.mdifferentiableAt_proj _) hsd
      (mfderiv (IB.prod IG) IB (proj G P) (s b) w)
    rw [← hcomp, hid.mfderiv_eq, mfderiv_id]
    -- What remains is the identity composed with `tangentSpaceCast` between the tangent spaces at
    -- `b` and at `π (s b)`, which are the same model space `EB`; `rfl` sees through the cast.
    rfl
  have hcomp := mfderiv_comp_apply b hF hsd (mfderiv (IB.prod IG) IB (proj G P) (s b) w)
  rw [hA.eq_of_mem_horizontalDistribution_of_mfderiv_proj_eq hw (hs.mfderiv_mem b hb _)
    hprojs.symm, ← hcomp, comp_def,
    ((hasMFDerivAt_const (I := IB) (I' := 𝓘(ℝ, EG)) c b).congr_of_eventuallyEq hc).mfderiv,
    ContinuousLinearMap.comp_zero]
  -- The zero map is applied to a vector of the tangent space at `π (s b)` rather than at `b`, the
  -- same model space `EB`, so no rewrite lemma matches; `rfl` sees through the identification.
  rfl

/-- **Uniqueness of horizontal local sections.** Two horizontal sections of a principal connection
which agree at a point of a preconnected open set contained in both of their domains agree on that
set. -/
theorem eqOn_of_isHorizontalSectionOn (hA : IsConnectionForm A)
    {s s' : B → ManifoldTotalSpace G P} {U U' V : Set B} (hs : IsHorizontalSectionOn A s U)
    (hs' : IsHorizontalSectionOn A s' U') (hV : IsOpen V) (hVc : IsPreconnected V) (hVU : V ⊆ U)
    (hVU' : V ⊆ U') {b : B} (hb : b ∈ V) (h : s b = s' b) : EqOn s s' V :=
  hA.eqOn_of_mfderiv_mem_horizontalDistribution hV hVc
    ((hs.contMDiffOn.mono hVU).mdifferentiableOn (by simp))
    ((hs'.contMDiffOn.mono hVU').mdifferentiableOn (by simp))
    (fun c hc ↦ by rw [hs.proj_apply c (hVU hc), hs'.proj_apply c (hVU' hc)])
    (fun c hc ↦ hs.mfderiv_mem c (hVU hc)) (fun c hc ↦ hs'.mfderiv_mem c (hVU' hc)) hb h

end IsConnectionForm

/-- **Horizontal local sections agree near a common value.** Let `A` be a principal connection.
If two horizontal local sections of `A` over open sets agree at a common point `b`, they agree on a
neighbourhood of `b`. -/
theorem IsHorizontalSectionOn.eventuallyEq_of_apply_eq {U V : Set B}
    {s t : B → ManifoldTotalSpace G P}
    (hs : IsHorizontalSectionOn A s U) (hA : IsConnectionForm A) (hU : IsOpen U) (hV : IsOpen V)
    (ht : IsHorizontalSectionOn A t V) {b : B} (hbU : b ∈ U) (hbV : b ∈ V) (h : s b = t b) :
    s =ᶠ[𝓝 b] t := by
  have := IB.locallyPathConnectedSpace_of_chartedSpace B
  obtain ⟨N, ⟨hN, hbN, hN'⟩, hNUV⟩ :=
    (LocallyConnectedSpace.open_connected_basis b).mem_iff.1 ((hU.inter hV).mem_nhds ⟨hbU, hbV⟩)
  exact eventuallyEq_of_mem (hN.mem_nhds hbN) <|
    hA.eqOn_of_isHorizontalSectionOn hs ht hN hN'.isPreconnected
      (fun _ hx ↦ (hNUV hx).1) (fun _ hx ↦ (hNUV hx).2) hbN h

end TauCeti.PrincipalBundle
