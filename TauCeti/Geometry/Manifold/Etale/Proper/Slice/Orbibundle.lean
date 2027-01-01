/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.Orbibundle.Principal
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.Connection

/-!
# The principal orbibundle of a slice presentation

Let a Lie group `G` act properly on a manifold `M`, and let `σ : X → M` be a smooth family of
slices for which `(h, y) ↦ h • σ y` is a local diffeomorphism `G × X → M`. The pullback of `G ⋉ M`
along `σ` is a proper étale Lie groupoid (`TauCeti.SliceGroupoid`), whose arrows `x ⟶ y` are the
`h ∈ G` with `h • σ x = σ y`. They act on `X × G` by `(x, t) ↦ (y, h t)`. This file shows that
`X × G`, as the total space of the trivial principal bundle over the objects, is a principal
orbibundle (`TauCeti.isPrincipalOrbibundle_sliceOrbibundleAction`). When the slices meet every
orbit, the groupoid presents the quotient orbifold `M / G`, the quotient of `X × G` by the arrows is
`M` (`TauCeti.surjective_sliceBundleMap_iff`, `TauCeti.sliceBundleMap_eq_sliceBundleMap_iff`), and
this is the principal orbibundle `M → M / G`.

The slice connection `π^* A` (`TauCeti.sliceConnectionForm`), the pullback of a `𝔤`-valued one-form
`A` on `M` along `π(x, t) = t⁻¹ • σ x`, is an invariant form on it
(`TauCeti.mpullback_sliceConnectionForm_mem_invariantForms`), because `π` is constant on the orbits
of the arrows. For a locally free action of a compact group, `A` can be chosen so that `π^* A` is an
invariant connection form
(`TauCeti.exists_isConnectionForm_mpullback_sliceConnectionForm_mem_invariantForms`). When `M` is a
regular level of the moment map of a torus action, this is the connection on the level bundle whose
curvature enters the Duistermaat–Heckman theorem.

## Main definitions

* `TauCeti.SliceGroupoid`: the slice presentation, the pullback of `G ⋉ M` along `σ`.
* `TauCeti.sliceOrbibundleAction`: the action of its arrows on the trivial principal bundle.

## Main results

* `TauCeti.isPrincipalOrbibundle_sliceOrbibundleAction`: the trivial bundle with this action is a
  principal orbibundle.
* `TauCeti.mpullback_sliceConnectionForm_mem_invariantForms`: the slice connection is invariant
  under the arrows.
* `TauCeti.exists_isConnectionForm_mpullback_sliceConnectionForm_mem_invariantForms`: for a locally
  free action of a compact Lie group, some slice connection is an invariant connection form.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Sections 5.4, 5.5 and 5.7 (étale
  presentations of locally free actions and principal bundles over Lie groupoids).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 30 (the connection on a level used for the Duistermaat–Heckman theorem).
-/

public section

noncomputable section

open Bundle CategoryTheory MulOpposite Topology
open scoped ContDiff Manifold

namespace TauCeti

open GroupoidAction ManifoldTotalSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [MulAction G M] [TopologicalSpace X] [ChartedSpace K X]

variable (G) in
/-- The **slice presentation** given by an action of `G` on `M` and a map `σ : X → M`: the pullback
of the action groupoid `G ⋉ M` along `σ`. Its objects are the points of `X` and its arrows `x ⟶ y`
are the elements `h` of `G` with `h • σ x = σ y`. -/
abbrev SliceGroupoid (σ : X → M) : Type _ :=
  InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)

/-- In the coordinates `X × G`, the anchor of the slice bundle is the first projection. -/
private theorem sliceBundleProj_diffeomorphProd (σ : X → M)
    (z : ManifoldTotalSpace G (Bundle.Trivial (SliceGroupoid G σ) G)) :
    sliceBundleProj G σ (diffeomorphProd ∞ (SliceGroupoid G σ) G J I z) =
      proj G (Bundle.Trivial (SliceGroupoid G σ) G) z := by
  obtain ⟨q, rfl⟩ := (homeomorph G (Bundle.Trivial (SliceGroupoid G σ) G)).surjective z
  exact (congrArg Prod.fst (diffeomorphProd_homeomorph ..)).trans (proj_homeomorph G _ _).symm

/-- In the coordinates `X × G`, the right action of `g` multiplies the second coordinate by `g`. -/
private theorem diffeomorphProd_op_smul (σ : X → M) (g : G)
    (z : ManifoldTotalSpace G (Bundle.Trivial (SliceGroupoid G σ) G)) :
    diffeomorphProd ∞ (SliceGroupoid G σ) G J I (op g • z) =
      ((diffeomorphProd ∞ (SliceGroupoid G σ) G J I z).1,
        (diffeomorphProd ∞ (SliceGroupoid G σ) G J I z).2 * g) := by
  obtain ⟨q, rfl⟩ := (homeomorph G (Bundle.Trivial (SliceGroupoid G σ) G)).surjective z
  rw [smul_homeomorph, diffeomorphProd_homeomorph, diffeomorphProd_homeomorph]
  exact Prod.ext rfl (op_smul_eq_mul g q.snd)

variable (I J) in
/-- The action of the arrows of the slice presentation on the total space of the trivial principal
bundle with fibre `G` over its objects: in the coordinates `X × G`, an arrow `h : x ⟶ y` sends
`(x, t)` to `(y, h t)` (`TauCeti.diffeomorphProd_act_sliceOrbibundleAction`). This is not an
instance, as the coordinates are taken with respect to the models `J` and `I`. -/
@[instance_reducible]
def sliceOrbibundleAction (σ : X → M) :
    GroupoidAction (SliceGroupoid G σ) (proj G (Bundle.Trivial (SliceGroupoid G σ) G)) :=
  .ofEquiv (p := sliceBundleProj G σ) (diffeomorphProd ∞ (SliceGroupoid G σ) G J I).toEquiv
    (sliceBundleProj_diffeomorphProd σ)

/-- An arrow `h : x ⟶ y` of the slice presentation acts on the total space of the trivial bundle
by `(x, t) ↦ (y, h t)`. -/
theorem diffeomorphProd_act_sliceOrbibundleAction (σ : X → M)
    (a : Quiver.Total (SliceGroupoid G σ))
    (z : ManifoldTotalSpace G (Bundle.Trivial (SliceGroupoid G σ) G))
    (h : a.left = proj G (Bundle.Trivial (SliceGroupoid G σ) G) z) :
    letI := sliceOrbibundleAction I J (G := G) σ
    diffeomorphProd ∞ (SliceGroupoid G σ) G J I (act a z h) =
      (a.right, a.hom.hom.hom * (diffeomorphProd ∞ (SliceGroupoid G σ) G J I z).2) := by
  let := sliceOrbibundleAction I J (G := G) σ
  exact ((isEquivariant_ofEquiv (p := sliceBundleProj G σ) _
    (sliceBundleProj_diffeomorphProd (I := I) (J := J) σ)).map_act a z h).trans
      (act_inducedActionCategoryProd a _ _)

variable [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ X]
  [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [J.Boundaryless]
  [T2Space X] [SecondCountableTopology X] [T2Space G]
  [SecondCountableTopology G] [T2Space M] [SecondCountableTopology M] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [ContinuousSMul G M] [ProperSMul G M] {σ : X → M}

/-- **The slice bundle is a principal orbibundle.** If a Lie group `G` acts continuously and
properly on `M`, and the slice map `(h, y) ↦ h • σ y` is a smooth local diffeomorphism `G × X → M`,
then the trivial principal bundle over the objects of the slice presentation, with the action
`(x, t) ↦ (y, h t)` of the arrows `h : x ⟶ y`, is a principal orbibundle. -/
theorem isPrincipalOrbibundle_sliceOrbibundleAction
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2) :
    let := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    let : IsManifold J ∞ (Quiver.Total (SliceGroupoid G σ)) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    let : IsLieGroupoid J J (SliceGroupoid G σ) :=
      (InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul hΦ).toIsLieGroupoid
    let := sliceOrbibundleAction I J (G := G) σ
    IsPrincipalOrbibundle J J I G (Bundle.Trivial (SliceGroupoid G σ) G) := by
  intro _ _ _ _
  have := isLieGroupoidAction_inducedActionCategoryProd hΦ
  have hd := isLieGroupoidAction_ofEquiv J J (p := sliceBundleProj G σ)
    (diffeomorphProd ∞ (SliceGroupoid G σ) G J I) (sliceBundleProj_diffeomorphProd σ)
  refine { hd with act_op_smul := fun a g x h ↦ ?_ }
  apply (diffeomorphProd ∞ (SliceGroupoid G σ) G J I).injective
  rw [Diffeomorph.coe_toEquiv, diffeomorphProd_op_smul, diffeomorphProd_act_sliceOrbibundleAction,
    diffeomorphProd_act_sliceOrbibundleAction, diffeomorphProd_op_smul, mul_assoc]

/-- **The slice connection is invariant.** For every `𝔤`-valued one-form `A` on `M`, the pullback
`π^* A` along `π(x, t) = t⁻¹ • σ x` (`TauCeti.sliceConnectionForm`) is invariant under the arrows of
the slice presentation, as a form on the total space of the principal orbibundle. -/
theorem mpullback_sliceConnectionForm_mem_invariantForms [IsManifold I' ∞ M]
    [ContMDiffSMul I I' ∞ G M]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hσ : ContMDiff J I' ∞ σ) (A : SmoothForm I' M E 1) :
    let := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    let : IsManifold J ∞ (Quiver.Total (SliceGroupoid G σ)) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    let : IsLieGroupoid J J (SliceGroupoid G σ) :=
      (InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul hΦ).toIsLieGroupoid
    let := sliceOrbibundleAction I J (G := G) σ
    have := isPrincipalOrbibundle_sliceOrbibundleAction hΦ
    SmoothForm.mpullback (diffeomorphProd ∞ (SliceGroupoid G σ) G J I)
        (diffeomorphProd ∞ (SliceGroupoid G σ) G J I).contMDiff (sliceConnectionForm I G σ hσ A) ∈
      IsLieGroupoidAction.invariantForms J J (J.prod I)
        (proj G (Bundle.Trivial (SliceGroupoid G σ) G)) E 1 := by
  intro _ _ _ _ _
  rw [sliceConnectionForm_def, SmoothForm.mpullback_mpullback]
  refine IsLieGroupoidAction.mpullback_mem_invariantForms _ (fun a z h ↦ ?_) A
  rw [Function.comp_apply, Function.comp_apply, diffeomorphProd_act_sliceOrbibundleAction]
  exact sliceBundleMap_act a _ (h.trans (sliceBundleProj_diffeomorphProd σ z).symm)

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **Invariant connections from locally free actions.** Let a compact Lie group `G` act smoothly on
`M` with trivial isotropy algebras, and let `σ` be a smooth family of slices whose slice map is a
local diffeomorphism. Then `M` has a `𝔤`-valued one-form `A` for which the slice connection `π^* A`
is an invariant connection form on the principal orbibundle of the slice presentation. -/
theorem exists_isConnectionForm_mpullback_sliceConnectionForm_mem_invariantForms
    [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M] [FiniteDimensional ℝ E'] [CompactSpace G]
    [SigmaCompactSpace M]
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥)
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hσ : ContMDiff J I' ∞ σ) :
    let := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    let : IsManifold J ∞ (Quiver.Total (SliceGroupoid G σ)) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    let : IsLieGroupoid J J (SliceGroupoid G σ) :=
      (InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul hΦ).toIsLieGroupoid
    let := sliceOrbibundleAction I J (G := G) σ
    have := isPrincipalOrbibundle_sliceOrbibundleAction hΦ
    ∃ A : SmoothForm I' M E 1,
      PrincipalBundle.IsConnectionForm (SmoothForm.mpullback
        (diffeomorphProd ∞ (SliceGroupoid G σ) G J I)
        (diffeomorphProd ∞ (SliceGroupoid G σ) G J I).contMDiff (sliceConnectionForm I G σ hσ A)) ∧
      SmoothForm.mpullback (diffeomorphProd ∞ (SliceGroupoid G σ) G J I)
          (diffeomorphProd ∞ (SliceGroupoid G σ) G J I).contMDiff
          (sliceConnectionForm I G σ hσ A) ∈
        IsLieGroupoidAction.invariantForms J J (J.prod I)
          (proj G (Bundle.Trivial (SliceGroupoid G σ) G)) E 1 := by
  intro _ _ _ _ _
  obtain ⟨A, -, hA⟩ :=
    exists_isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm (J := J) (σ := σ) h
  exact ⟨A, hA hσ, mpullback_sliceConnectionForm_mem_invariantForms hΦ hσ A⟩

end TauCeti
