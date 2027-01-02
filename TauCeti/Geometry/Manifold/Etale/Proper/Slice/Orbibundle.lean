/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.Orbibundle.Principal.Connection
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.Connection

/-!
# The principal orbibundle of a slice presentation

Let a Lie group `G` act smoothly on a manifold `M`, and let `σ : X → M` be a family of slices: the
slice map `(h, y) ↦ h • σ y` is a local diffeomorphism `G × X → M`. The pullback of the action
groupoid `G ⋉ M` along `σ` has the objects `X` and the arrows `h : x ⟶ y` with `h • σ x = σ y`. For
a proper action it is a proper étale groupoid, which presents the orbifold `M / G` when the slices
meet every orbit. The label `h` is a smooth function of the arrow, so the trivial bundle `X × G`
with the arrows acting by `(x, t) ↦ (y, h t)` is a principal orbibundle over this groupoid
(`TauCeti.sliceOrbibundle`). It represents the principal `G`-bundle `M → M / G` of a locally free
action. The isotropy homomorphism at `(x, t)` is the label conjugated by `t`
(`TauCeti.isotropyHom_sliceOrbibundle`), and the action of the arrows is that of
`TauCeti.GroupoidAction.instInducedActionCategoryProd`
(`TauCeti.isEquivariant_diffeomorphProd_sliceOrbibundle`).

The map `π(x, t) = t⁻¹ • σ x` from `X × G` to `M` is constant along the arrows, so the pullback
`π^* α` of every form `α` on `M` is an invariant form
(`TauCeti.mpullback_sliceBundleMap_mem_invariantForms`). In particular the slice connection `π^* A`
of a `𝔤`-valued one-form `A` on `M` is invariant. For a locally free action of a compact Lie group
there is such an `A` for which `π^* A` is a connection form, so the orbibundle carries an invariant
connection (`TauCeti.exists_isConnectionForm_mem_invariantForms_sliceOrbibundle`). Its central
curvature form for an `Ad`-invariant linear map `L` is the form `⟨L, d (σ^* A)⟩` on `X`
(`TauCeti.curvaturePairing_sliceConnectionForm_eq`), the curvature term in the Duistermaat–Heckman
variation of reduced symplectic forms over slice presentations.

## Main definitions

* `TauCeti.sliceOrbibundle`: the principal orbibundle `X × G` of a slice presentation.

## Main results

* `TauCeti.isotropyHom_sliceOrbibundle`: its isotropy homomorphisms are given by the labels.
* `TauCeti.isEquivariant_diffeomorphProd_sliceOrbibundle`: its action on the total space is the
  action of the arrows on `X × G`.
* `TauCeti.mpullback_sliceBundleMap_mem_invariantForms`: forms pulled back from `M` are invariant.
* `TauCeti.exists_isConnectionForm_mem_invariantForms_sliceOrbibundle`: for a locally free action
  of a compact Lie group, the principal orbibundle carries an invariant connection.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Sections 5.3, 5.4 and 5.7.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 30 (the connection on a level used for the Duistermaat–Heckman theorem).
-/

public section

noncomputable section

open Bundle CategoryTheory TauCeti.PrincipalBundle TauCeti.PrincipalOrbibundle
open CategoryTheory.InducedCategory
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  [TopologicalSpace X] [ChartedSpace K X] {σ : X → M}

/-! ### The orbibundle -/

section Structure

variable {n : ℕ∞ω} [ContinuousInv G] [LieGroup I n G]

/-- **The principal orbibundle of a slice presentation**: the trivial bundle `X × G` over the
objects of the pullback of `G ⋉ M` along `σ`, on which an arrow `x ⟶ y` labelled by `h`, with
`h • σ x = σ y`, acts by `(x, t) ↦ (y, h t)`. -/
def sliceOrbibundle (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    PrincipalOrbibundle J I n G (Trivial (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G) :=
  letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  .ofTrivial (fun a ↦ a.hom.hom) (fun _ ↦ by rw [InducedCategory.id_hom, ActionCategory.id_hom])
    (fun _ _ _ _ _ ↦ by rw [InducedCategory.comp_hom, ActionCategory.comp_hom])
    (contMDiff_label_of_isLocalDiffeomorph_smul hΦ)

/-- An arrow labelled by `h` acts on the fibres of the orbibundle by `t ↦ h t`. -/
@[simp]
theorem sliceOrbibundle_act (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    {x y : InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)}
    (a : x ⟶ y) (t : G) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    (sliceOrbibundle hΦ).act a t = a.hom.hom * t :=
  letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  ofTrivial_act _ _ _ _ a t

/-- **The isotropy homomorphism of a slice presentation.** At the point `t` of the fibre over `x`,
an arrow `x ⟶ x` labelled by `h`, with `h • σ x = σ x`, is sent to `t⁻¹ h t`. -/
@[simp]
theorem isotropyHom_sliceOrbibundle
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    {x : InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)}
    (t : G) (f : End x) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    (sliceOrbibundle hΦ).isotropyHom (x := x) t f = t⁻¹ * f.asHom.hom.hom * t :=
  letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  isotropyHom_ofTrivial _ _ _ _ t f

/-- **The action on the total space.** The identification of the total space of the orbibundle with
`X × G` carries the action of the arrows to the action `(x, t) ↦ (y, h t)` on `X × G` of
`TauCeti.GroupoidAction.instInducedActionCategoryProd`. -/
theorem isEquivariant_diffeomorphProd_sliceOrbibundle
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI := (sliceOrbibundle hΦ).toGroupoidAction
    GroupoidAction.IsEquivariant (ManifoldTotalSpace.proj G (Trivial (InducedCategory
        (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G))
      (sliceBundleProj G σ) (ManifoldTotalSpace.diffeomorphProd n (InducedCategory
        (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G J I) := by
  let := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  let := (sliceOrbibundle hΦ).toGroupoidAction
  refine ⟨fun z ↦ congrArg Prod.fst (ManifoldTotalSpace.diffeomorphProd_apply n J I z),
    fun a z h ↦ ?_⟩
  obtain ⟨⟨x, t⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G _).surjective z
  obtain rfl : a.left = x := h.trans (ManifoldTotalSpace.proj_homeomorph G x t)
  rw [toGroupoidAction_act_homeomorph, ManifoldTotalSpace.diffeomorphProd_homeomorph,
    sliceOrbibundle_act]
  -- The diffeomorphism takes values in `C × G` for the type `C` of objects, an `InducedCategory`,
  -- while the action of the arrows is stated on `X × G`. The synonym `C` of `X` is not unfolded by
  -- `rw`, so the two evaluation lemmas are combined as terms, with their sides read in `X × G`.
  exact ((GroupoidAction.act_inducedActionCategoryProd a _ _).trans (congrArg
    (fun q : X × G ↦ ((a.right, a.hom.hom.hom * q.2) : X × G))
    (ManifoldTotalSpace.diffeomorphProd_homeomorph n J I ⟨a.left, t⟩))).symm

end Structure

/-! ### Invariant forms -/

section Forms

variable [LieGroup I ∞ G] [ContinuousInv G] [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M]
  [IsManifold J ∞ X]
  (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)

/-- **Forms pulled back from `M` are invariant.** The pullback of a form `α` on `M` along the map
`(x, t) ↦ t⁻¹ • σ x`, read on the total space of the orbibundle, is invariant under the arrows,
because this map is. No condition on `α` is needed. -/
theorem mpullback_sliceBundleMap_mem_invariantForms {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {k : ℕ} (α : SmoothForm I' M V k) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    SmoothForm.mpullback _ (ManifoldTotalSpace.diffeomorphProd ∞ (InducedCategory
        (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G J I).contMDiff
        (SmoothForm.mpullback (sliceBundleMap σ)
          (contMDiff_sliceBundleMap (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff)) α) ∈
      (sliceOrbibundle hΦ).invariantForms
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) V k := by
  let := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
    (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
  rw [SmoothForm.mpullback_mpullback]
  refine mpullback_mem_invariantForms _ (fun {x y} a t ↦ ?_) α
  rw [Function.comp_apply, Function.comp_apply, ManifoldTotalSpace.diffeomorphProd_homeomorph,
    ManifoldTotalSpace.diffeomorphProd_homeomorph, sliceOrbibundle_act]
  -- The objects `x y` lie in the `InducedCategory` synonym `C` of `X`, and `sliceBundleMap_act`
  -- reads them as points of `X`; the point `(x, t)` is `(x, t) : X × G` through this synonym.
  simpa only [GroupoidAction.act_inducedActionCategoryProd] using
    sliceBundleMap_act ⟨x, y, a⟩ (x, t) rfl

/-- **The slice connection is invariant.** For every `𝔤`-valued one-form `A` on `M`, the slice
connection, read on the total space of the orbibundle, is invariant under the arrows. -/
theorem mpullback_diffeomorphProd_sliceConnectionForm_mem_invariantForms (A : SmoothForm I' M E 1) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    SmoothForm.mpullback _ (ManifoldTotalSpace.diffeomorphProd ∞ (InducedCategory
        (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G J I).contMDiff
        (sliceConnectionForm I G σ (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) A) ∈
      (sliceOrbibundle hΦ).invariantForms
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) E 1 := by
  rw [sliceConnectionForm_def]
  exact mpullback_sliceBundleMap_mem_invariantForms hΦ A

end Forms

/-! ### Locally free actions -/

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Slice presentations of locally free actions carry invariant connections.** Let a compact Lie
group `G` act smoothly on a σ-compact Hausdorff manifold `M` with trivial isotropy algebras, and let
the slice map `(h, y) ↦ h • σ y` be a local diffeomorphism. Then the principal orbibundle `X × G` of
the slice presentation carries a connection form which is invariant under the arrows. -/
theorem exists_isConnectionForm_mem_invariantForms_sliceOrbibundle [LieGroup I ∞ G]
    [ContinuousInv G] [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M] [IsManifold J ∞ X]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [CompactSpace G] [T2Space M]
    [SigmaCompactSpace M]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    ∃ A : SmoothForm (J.prod I) (ManifoldTotalSpace G (Trivial (InducedCategory
        (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G)) E 1,
      IsConnectionForm A ∧ A ∈ (sliceOrbibundle hΦ).invariantForms
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) E 1 := by
  obtain ⟨A, -, hA⟩ :=
    exists_isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm (J := J) (σ := σ) h
  exact ⟨_, hA (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff),
    mpullback_diffeomorphProd_sliceConnectionForm_mem_invariantForms hΦ A⟩

end TauCeti
