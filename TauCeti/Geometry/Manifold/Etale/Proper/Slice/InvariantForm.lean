/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.Category.InvariantForm
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice
import TauCeti.Geometry.Manifold.GroupAction.InvariantForm

/-!
# Invariant forms on the slice presentation of a locally free action

Let a Lie group `G` act smoothly on a manifold `M`, and let `σ : X → M` be a smooth map whose
slice map `(h, y) ↦ h • σ y` is a local diffeomorphism `G × X → M`. The pullback of the action
groupoid `G ⋉ M` along `σ`, the induced category
`CategoryTheory.InducedCategory (ActionCategory G M) σ`, has the points of `X` as objects and the
elements `g ∈ G` with `g • σ x = σ y` as arrows from `x` to `y`; with the charts of `X` pulled back
along the source it is an étale Lie groupoid, proper when the action is
(`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`). A form on
the orbit space `M ⧸ G` is presented by a form on its objects whose pullbacks along the source and
the target of the arrows agree (`TauCeti.Quiver.invariantForms`).

This file shows how such forms arise from `M`. If a form `α` on `M` is invariant under every
element of `G` and vanishes as soon as one of its arguments is an orbit direction `ξ_M(y)`, then
its pullback `σ^* α` to the objects is an invariant form of the slice presentation
(`CategoryTheory.InducedCategory.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul`). These
are the two conditions under which `α` is an invariant form of the action groupoid `G ⋉ M` itself
(`mpullback_objectDiffeomorph_mem_invariantForms_iff_forall_smul_and_apply_eq_zero`, in the
namespace `TauCeti.ActionGroupoid`).

The labels of the arrows are not constant: an arrow from `x'` to `y'` has a label `γ` with
`σ y' = γ • σ x'`, and this label depends smoothly on the arrow
(`CategoryTheory.InducedCategory.contMDiff_label_of_isLocalDiffeomorph_smul`). The form
`α` does not see the varying label: the derivative of the arrow's `γ • σ x'` is a translate of the
derivative of `σ` along the source plus orbit directions, which `α` kills, and the translate is
undone by the invariance of `α` (`TauCeti.RoughForm.mpullback_eq_of_eventually_smul_eq`).

## Main results

* `CategoryTheory.InducedCategory.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul`: the
  pullback along a slice of an invariant form vanishing on the orbit directions is an invariant
  form of the slice presentation.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
* A. Adem, J. Leida and Y. Ruan, *Orbifolds and stringy topology*, Cambridge Tracts in
  Mathematics 171, Cambridge University Press, 2007, Chapter 2 (differential forms on a presenting
  groupoid as the forms on objects with `s^* φ = t^* φ`).
-/

public section

open CategoryTheory TauCeti Topology Filter
open scoped ContDiff Manifold

namespace CategoryTheory.InducedCategory

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [ContinuousInv G] [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [MulAction G M]
  [ContMDiffSMul I I' ∞ G M]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] {σ : X → M}

/-- **Invariant forms on the slice presentation.** Let the slice map `(h, y) ↦ h • σ y` be a
smooth local diffeomorphism `G × X → M`, and give the total arrows of the pullback of `G ⋉ M`
along `σ` the charts of `X` pulled back along the source. If a form `α` on `M` is invariant under
every element of `G` and vanishes at each point `y` as soon as one of its arguments lies in the
orbit tangent space `𝔤 · y`, then its pullback `σ^* α` is an invariant form of the slice
presentation: its pullbacks along the source and the target of the arrows agree. -/
theorem mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ} {α : SmoothForm I' M V k}
    (hinv : ∀ g : G, SmoothForm.mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hvert : ∀ (y : M) (v : Fin k → TangentSpace I' y) (j : Fin k),
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent y → α.val y v = 0) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    SmoothForm.mpullback σ (TauCeti.contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) α ∈
      TauCeti.Quiver.invariantForms J J
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) V k := by
  set hs := isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ.isLocalHomeomorph
  let := hs.chartedSpaceComap (H := K)
  let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) := hs.isManifold_chartedSpaceComap
  have hσ := TauCeti.contMDiff_of_contMDiff_smul_slice hΦ.contMDiff
  rw [TauCeti.Quiver.mem_invariantForms_iff, SmoothForm.mpullback_mpullback,
    SmoothForm.mpullback_mpullback]
  refine Subtype.ext <| funext fun a ↦ ?_
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  have hsrc := (hσ.comp (hs.contMDiff_chartedSpaceComap (I := J) (n := ∞))) a
  -- The target composed with `σ` is the source composed with `σ`, moved by the label, which
  -- depends smoothly on the arrow.
  exact (RoughForm.mpullback_eq_of_eventually_smul_eq (I := I)
    (by rw [← SmoothForm.coe_mpullback _ (ContMDiffSMul.contMDiff_const_smul (I := I) _), hinv])
    (fun v j ↦ hvert _ v j) (γ := fun b ↦ b.hom.hom.hom)
    ((contMDiff_label_of_isLocalDiffeomorph_smul hΦ a).mdifferentiableAt (by simp))
    (hsrc.mdifferentiableAt (by simp))
    (Eventually.of_forall fun b ↦ ActionCategory.hom_smul b.hom.hom)).symm

end CategoryTheory.InducedCategory
