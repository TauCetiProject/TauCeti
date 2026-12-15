/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.FundamentalVectorField
public import TauCeti.Geometry.Manifold.Category.InvariantForm
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.PrincipalBundle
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

**The principal bundle.** The principal bundle `X × G` of the slice presentation stands in for
the projection `M → M ⧸ G`: it has a projection `X × G → X` to the objects
(`TauCeti.sliceBundleProj`) and a map `(x, t) ↦ t⁻¹ • σ x` to `M` (`TauCeti.sliceBundleMap`),
whose fibres are the orbits of the arrows (`TauCeti.sliceBundleMap_eq_sliceBundleMap_iff`). The
forms `α` and `σ^* α` correspond to each other through it: for a smooth `σ`, the map to `M` pulls
`α` back to the pullback of `σ^* α` along the projection
(`TauCeti.SmoothForm.mpullback_sliceBundleMap_eq_mpullback_sliceBundleProj`), again because `α`
does not see the varying group element `t⁻¹`. Pullback along the projection is injective, since
the unit section `x ↦ (x, 1)` is a right inverse, so `σ^* α` is the only form on the objects with
this property (`TauCeti.SmoothForm.mpullback_sliceBundleProj_eq_mpullback_sliceBundleMap_iff`).
Neither statement uses that the slice map is a local diffeomorphism.

## Main results

* `CategoryTheory.InducedCategory.mpullback_mem_invariantForms_of_isLocalDiffeomorph_smul`: the
  pullback along a slice of an invariant form vanishing on the orbit directions is an invariant
  form of the slice presentation.
* `TauCeti.SmoothForm.mpullback_sliceBundleMap_eq_mpullback_sliceBundleProj`: on the principal
  bundle, the pullback of such a form along the map to `M` is the pullback of its slice form along
  the projection.
* `TauCeti.SmoothForm.mpullback_sliceBundleProj_eq_mpullback_sliceBundleMap_iff`: the slice form is
  the only form on the objects with this property.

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

namespace CategoryTheory.InducedCategory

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

/-! ### Forms through the principal bundle -/

namespace TauCeti.SmoothForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

omit [ContinuousInv G] in
/-- **Forms on `M` read on the principal bundle of a slice presentation.** Let `σ : X → M` be
smooth, and let a form `α` on `M` be invariant under every element of `G` and vanish at each point
`y` as soon as one of its arguments lies in the orbit tangent space `𝔤 · y`. Then the map
`(x, t) ↦ t⁻¹ • σ x` from the principal bundle `X × G` to `M` pulls `α` back to the pullback of
`σ^* α` along the projection `X × G → X`. -/
theorem mpullback_sliceBundleMap_eq_mpullback_sliceBundleProj (hσ : ContMDiff J I' ∞ σ)
    {α : SmoothForm I' M V k}
    (hinv : ∀ g : G, mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hvert : ∀ (y : M) (v : Fin k → TangentSpace I' y) (j : Fin k),
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent y → α.val y v = 0) :
    mpullback (sliceBundleMap σ) (contMDiff_sliceBundleMap (I := I) hσ) α =
      mpullback (sliceBundleProj G σ) (contMDiff_sliceBundleProj (I := I) σ)
        (mpullback σ hσ α) := by
  have hinv' : ContMDiff (J.prod I) I ∞ fun q : X × G ↦ q.2⁻¹ :=
    (contMDiff_inv I ∞).comp contMDiff_snd
  -- The map to `M` moves `σ` of the projection by the varying group element `t⁻¹`, which `α`
  -- does not see.
  refine (mpullback_congr _ ((ContMDiffSMul.contMDiff_smul (I := I) (I' := I')).comp
    (hinv'.prodMk (hσ.comp contMDiff_fst))) (funext sliceBundleMap_apply) α).trans ?_
  rw [mpullback_mpullback]
  exact mpullback_smul_eq_mpullback hinv' (hσ.comp contMDiff_fst) hinv hvert

omit [ContinuousInv G] in
/-- **A form on the objects is determined by its pullback to the principal bundle.** Let
`σ : X → M` be smooth, and let a form `α` on `M` be invariant under every element of `G` and vanish
at each point `y` as soon as one of its arguments lies in the orbit tangent space `𝔤 · y`. A form
`β` on `X` pulls back along the projection `X × G → X` to the pullback of `α` along the map
`(x, t) ↦ t⁻¹ • σ x` to `M` exactly when `β = σ^* α`. -/
theorem mpullback_sliceBundleProj_eq_mpullback_sliceBundleMap_iff (hσ : ContMDiff J I' ∞ σ)
    {α : SmoothForm I' M V k}
    (hinv : ∀ g : G, mpullback (fun y : M ↦ g • y)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) α = α)
    (hvert : ∀ (y : M) (v : Fin k → TangentSpace I' y) (j : Fin k),
      v j ∈ (InfinitesimalAction.fundamental I G I' M).orbitTangent y → α.val y v = 0)
    {β : SmoothForm J X V k} :
    mpullback (sliceBundleProj G σ) (contMDiff_sliceBundleProj (I := I) σ) β =
        mpullback (sliceBundleMap σ) (contMDiff_sliceBundleMap (I := I) hσ) α ↔
      β = mpullback σ hσ α := by
  rw [mpullback_sliceBundleMap_eq_mpullback_sliceBundleProj hσ hinv hvert]
  -- The unit section `x ↦ (x, 1)` is a smooth right inverse of the projection.
  exact (mpullback_injective_of_rightInverse (contMDiff_sliceBundleProj (I := I) σ)
    (contMDiff_id.prodMk (contMDiff_const (c := (1 : G)))) fun _ ↦ rfl).eq_iff

end TauCeti.SmoothForm
