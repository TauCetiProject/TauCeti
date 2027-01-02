/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.Orbibundle.Principal.Connection
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.Connection
import TauCeti.Geometry.Manifold.FiberBundle.Principal.Trivial

/-!
# The principal orbibundle of a slice presentation

Let a Lie group `G` act on a manifold `M`, and let `σ : X → M` be a family of slices: the slice map
`(h, y) ↦ h • σ y` is a local diffeomorphism `G × X → M`. The pullback of `G ⋉ M` along `σ`
(`TauCeti.SliceGroupoid`, defined in `TauCeti.Geometry.Manifold.Etale.Proper.Slice`) has the objects
`X` and the arrows `h : x ⟶ y` with `h • σ x = σ y`, which act on `X × G` by `(x, t) ↦ (y, h t)`.
For a proper action it is a proper étale Lie groupoid. When the slices meet every orbit, it presents
the quotient orbifold `M / G`, the quotient of `X × G` by the arrows is `M`
(`TauCeti.surjective_sliceBundleMap_iff`, `TauCeti.sliceBundleMap_eq_sliceBundleMap_iff`), and
`X × G` is the principal orbibundle `M → M / G`.

This file describes this orbibundle in two ways.

* **As an action on the total space.** The arrows act on the total space of the trivial principal
  bundle over the objects (`TauCeti.sliceOrbibundleAction`), and for a proper action this is a
  principal orbibundle over the Lie groupoid of arrows
  (`TauCeti.isPrincipalOrbibundle_sliceOrbibundleAction`).
* **As an action on the fibres.** The label `h` is a smooth function of the arrow, so the trivial
  bundle carries a `TauCeti.PrincipalOrbibundle` structure (`TauCeti.sliceOrbibundle`). This needs
  no properness. The isotropy homomorphism at `(x, t)` is the label conjugated by `t`
  (`TauCeti.isotropyHom_sliceOrbibundle`).

The second structure induces the first action (`TauCeti.toGroupoidAction_sliceOrbibundle`).

The map `π(x, t) = t⁻¹ • σ x` from `X × G` to `M` is constant along the arrows, so the pullback
`π^* α` of every form `α` on `M` is an invariant form
(`TauCeti.mpullback_sliceBundleMap_mem_invariantForms`). In particular the slice connection `π^* A`
(`TauCeti.sliceConnectionForm`) of a `𝔤`-valued one-form `A` on `M` is invariant
(`TauCeti.mpullback_sliceConnectionForm_mem_invariantForms`,
`TauCeti.mpullback_diffeomorphProd_sliceConnectionForm_mem_invariantForms`). For a locally free
action of a compact Lie group there is such an `A` for which `π^* A` is a connection form, so the
orbibundle carries an invariant connection
(`TauCeti.exists_isConnectionForm_mem_invariantForms_sliceOrbibundle`). Its central curvature form
for an `Ad`-invariant linear map `L` is the form `⟨L, d (σ^* A)⟩` on `X`
(`TauCeti.curvaturePairing_sliceConnectionForm_eq`), the curvature term in the Duistermaat–Heckman
variation of reduced symplectic forms over slice presentations.

## Main definitions

* `TauCeti.sliceOrbibundleAction`: the action of the arrows on the total space of the trivial
  principal bundle.
* `TauCeti.sliceOrbibundle`: the principal orbibundle `X × G` of a slice presentation.

## Main results

* `TauCeti.isPrincipalOrbibundle_sliceOrbibundleAction`: for a proper action, the trivial bundle
  with the action of the arrows is a principal orbibundle over a Lie groupoid.
* `TauCeti.mpullback_sliceConnectionForm_mem_invariantForms`: the slice connection is invariant
  under this action.
* `TauCeti.isotropyHom_sliceOrbibundle`: the isotropy homomorphisms are given by the labels.
* `TauCeti.toGroupoidAction_sliceOrbibundle`: the action of `TauCeti.sliceOrbibundle` on the total
  space is `TauCeti.sliceOrbibundleAction`.
* `TauCeti.isEquivariant_diffeomorphProd_sliceOrbibundle`: this action is the action of the arrows
  on `X × G`.
* `TauCeti.mpullback_sliceBundleMap_mem_invariantForms`: forms pulled back from `M` are invariant.
* `TauCeti.exists_isConnectionForm_mem_invariantForms_sliceOrbibundle`: for a locally free action
  of a compact Lie group, the principal orbibundle carries an invariant connection.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices).
* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Sections 5.3, 5.4, 5.5 and 5.7 (étale
  presentations of locally free actions and principal bundles over Lie groupoids).
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lecture 30 (the connection on a level used for the Duistermaat–Heckman theorem).
-/

public section

noncomputable section

open Bundle CategoryTheory MulOpposite Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K}
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [MulAction G M] [TopologicalSpace X] [ChartedSpace K X]

/-! ### The action on the total space -/

section Action

open GroupoidAction ManifoldTotalSpace

variable (I J) in
/-- The action of the arrows of the slice presentation on the total space of the trivial principal
bundle with fibre `G` over its objects: in the coordinates `X × G`, an arrow `h : x ⟶ y` sends
`(x, t)` to `(y, h t)` (`TauCeti.diffeomorphProd_act_sliceOrbibundleAction`). This is not an
instance, as the coordinates are taken with respect to the models `J` and `I`. -/
@[instance_reducible]
def sliceOrbibundleAction (σ : X → M) :
    GroupoidAction (SliceGroupoid G σ) (proj G (Bundle.Trivial (SliceGroupoid G σ) G)) :=
  .ofEquiv (p := sliceBundleProj G σ) (diffeomorphProd ∞ (SliceGroupoid G σ) G J I).toEquiv
    fun _ ↦ by simp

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
    fun _ ↦ by simp).map_act a z h).trans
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
    (q := proj G (Bundle.Trivial (SliceGroupoid G σ) G))
    (diffeomorphProd ∞ (SliceGroupoid G σ) G J I) fun _ ↦ by simp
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
  exact sliceBundleMap_act a _ (h.trans (by rw [diffeomorphProd_apply]))

end Action

open TauCeti.PrincipalBundle TauCeti.PrincipalOrbibundle CategoryTheory.InducedCategory

variable [TopologicalSpace M] [ChartedSpace H' M] {σ : X → M}

/-! ### The action on the fibres -/

section Structure

variable {n : ℕ∞ω} [ContinuousInv G] [LieGroup I n G]

/-- **The principal orbibundle of a slice presentation**: the trivial bundle `X × G` over the
objects of the pullback of `G ⋉ M` along `σ`, on which an arrow `x ⟶ y` labelled by `h`, with
`h • σ x = σ y`, acts by `(x, t) ↦ (y, h t)`. -/
def sliceOrbibundle (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    PrincipalOrbibundle J I n G (Trivial (SliceGroupoid G σ) G) :=
  letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  .ofTrivial (fun a ↦ a.hom.hom) (fun _ ↦ by rw [InducedCategory.id_hom, ActionCategory.id_hom])
    (fun _ _ _ _ _ ↦ by rw [InducedCategory.comp_hom, ActionCategory.comp_hom])
    (contMDiff_label_of_isLocalDiffeomorph_smul hΦ)

/-- An arrow labelled by `h` acts on the fibres of the orbibundle by `t ↦ h t`. -/
@[simp]
theorem sliceOrbibundle_act (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)
    {x y : SliceGroupoid G σ} (a : x ⟶ y) (t : G) :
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
    {x : SliceGroupoid G σ} (t : G) (f : End x) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    (sliceOrbibundle hΦ).isotropyHom (x := x) t f = t⁻¹ * f.asHom.hom.hom * t :=
  letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  isotropyHom_ofTrivial _ _ _ _ t f

/-- The action of the arrows on the total space induced by `TauCeti.sliceOrbibundle` is
`TauCeti.sliceOrbibundleAction`. -/
theorem toGroupoidAction_sliceOrbibundle
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    (sliceOrbibundle hΦ).toGroupoidAction = sliceOrbibundleAction I J σ := by
  let := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  refine GroupoidAction.ext (funext fun a ↦ funext fun z ↦ funext fun h ↦ ?_)
  obtain ⟨t, rfl⟩ := ManifoldTotalSpace.exists_homeomorph_mk_eq h.symm
  apply (ManifoldTotalSpace.diffeomorphProd ∞ (SliceGroupoid G σ) G J I).injective
  rw [Diffeomorph.coe_toEquiv, toGroupoidAction_act_homeomorph,
    diffeomorphProd_act_sliceOrbibundleAction, ManifoldTotalSpace.diffeomorphProd_homeomorph,
    ManifoldTotalSpace.diffeomorphProd_homeomorph, sliceOrbibundle_act]

/-- **The action on the total space.** The identification of the total space of the orbibundle with
`X × G` carries the action of the arrows to the action `(x, t) ↦ (y, h t)` on `X × G` of
`TauCeti.GroupoidAction.instInducedActionCategoryProd`. -/
theorem isEquivariant_diffeomorphProd_sliceOrbibundle
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    letI := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI := (sliceOrbibundle hΦ).toGroupoidAction
    GroupoidAction.IsEquivariant (ManifoldTotalSpace.proj G (Trivial (SliceGroupoid G σ) G))
      (sliceBundleProj G σ) (ManifoldTotalSpace.diffeomorphProd n (SliceGroupoid G σ) G J I) := by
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
    letI : IsManifold J ∞ (Quiver.Total (SliceGroupoid G σ)) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    SmoothForm.mpullback _
        (ManifoldTotalSpace.diffeomorphProd ∞ (SliceGroupoid G σ) G J I).contMDiff
        (SmoothForm.mpullback (sliceBundleMap σ)
          (contMDiff_sliceBundleMap (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff)) α) ∈
      (sliceOrbibundle hΦ).invariantForms
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) V k := by
  let := (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  let : IsManifold J ∞ (Quiver.Total (SliceGroupoid G σ)) :=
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
    letI : IsManifold J ∞ (Quiver.Total (SliceGroupoid G σ)) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    SmoothForm.mpullback _
        (ManifoldTotalSpace.diffeomorphProd ∞ (SliceGroupoid G σ) G J I).contMDiff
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
    letI : IsManifold J ∞ (Quiver.Total (SliceGroupoid G σ)) :=
      (isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    ∃ A : SmoothForm (J.prod I) (ManifoldTotalSpace G (Trivial (SliceGroupoid G σ) G)) E 1,
      IsConnectionForm A ∧ A ∈ (sliceOrbibundle hΦ).invariantForms
        ((isLocalHomeomorph_source_of_isLocalHomeomorph_smul
          hΦ.isLocalHomeomorph).contMDiff_chartedSpaceComap)
        (contMDiff_target_of_isLocalDiffeomorph_smul hΦ) E 1 := by
  obtain ⟨A, -, hA⟩ :=
    exists_isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm (J := J) (σ := σ) h
  exact ⟨_, hA (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff),
    mpullback_diffeomorphProd_sliceConnectionForm_mem_invariantForms hΦ A⟩

end TauCeti
