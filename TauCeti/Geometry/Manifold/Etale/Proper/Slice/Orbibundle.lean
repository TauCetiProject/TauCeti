/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Category.Orbibundle.Principal.Connection
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.Connection

/-!
# The principal orbibundle of a slice presentation

Let a Lie group `G` act on `M` and let `σ : X → M` be a family of slices, a map whose slice map
`(h, y) ↦ h • σ y` is a local diffeomorphism `G × X → M`. The pullback of the action groupoid
`G ⋉ M` along `σ` is the slice presentation of the orbit space of the saturation `G • σ(X)`, an
open subset of `M`, and so of the whole orbit space `M ⧸ G` when the slices meet every orbit: its
objects are the points of `X` and its arrows `x ⟶ y` are the elements `h` with `h • σ x = σ y`.
They act on `X × G` by `(x, t) ↦ (y, h t)` (`TauCeti.GroupoidAction.instInducedActionCategoryProd`),
and this is the lift to the presentation of the projection `G • σ(X) → G • σ(X) ⧸ G`.

This file identifies that action with a principal orbibundle
(`IsLocalDiffeomorph.slicePrincipalOrbibundle`), the one on the trivial bundle whose transition
functor is the label functor `h ↦ h` (`CategoryTheory.InducedCategory.labelFunctor`). The
diffeomorphism `TauCeti.ManifoldTotalSpace.diffeomorphProd` of its total space with `X × G` carries
the action of the arrows to the action above
(`IsLocalDiffeomorph.diffeomorphProd_slicePrincipalOrbibundle_act`).

The fibres remember the stabilizers. The isotropy homomorphism at `(x, t)` is `h ↦ t⁻¹ h t`
(`IsLocalDiffeomorph.isotropyHom_slicePrincipalOrbibundle`), so it is injective. At `(x, 1)` its
range is the stabilizer of `σ x`
(`IsLocalDiffeomorph.range_isotropyHom_slicePrincipalOrbibundle`), including the elements which act
trivially near `σ x`, and at `(x, t)` it is the conjugate of that stabilizer by `t⁻¹`.

For a smooth action, with `X` Hausdorff and `X` and `G` second countable, the presentation is a Lie
groupoid (`IsLocalDiffeomorph.isLieGroupoid_inducedCategory`). The action need not be proper. Let
`A` be a `𝔤`-valued one-form on `M` with `A(ξ_M) = -ξ` and `(a • ·)^* A = Ad(a) ∘ A`. The slice
connection, the pullback of `A` along `(x, t) ↦ t⁻¹ • σ x` (`TauCeti.sliceConnectionForm`), is an
invariant connection form on the principal orbibundle
(`IsLocalDiffeomorph.isInvariantConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm`),
since that map is constant along the arrows. So for a locally free action of a compact Lie group the
principal orbibundle of every slice presentation carries an invariant connection
(`IsLocalDiffeomorph.exists_isInvariantConnectionForm_slicePrincipalOrbibundle`). For the stabilizer
`G_c` of a value `c` acting locally freely on a level `μ⁻¹(c)` of a moment map, and slices meeting
every orbit of the level, this is the level bundle over the reduced orbifold with a connection.

## Main definitions

* `IsLocalDiffeomorph.slicePrincipalOrbibundle`: the principal orbibundle of a slice presentation.

## Main results

* `IsLocalDiffeomorph.diffeomorphProd_slicePrincipalOrbibundle_act`: its arrows act on the total
  space as on `X × G`.
* `IsLocalDiffeomorph.injective_isotropyHom_slicePrincipalOrbibundle`: its isotropy homomorphisms
  are injective.
* `IsLocalDiffeomorph.range_isotropyHom_slicePrincipalOrbibundle`: at the point `(x, 1)`, the range
  of the isotropy homomorphism is the stabilizer of `σ x`. At `(x, t)` it is the conjugate of the
  stabilizer by `t⁻¹`, by `IsLocalDiffeomorph.isotropyHom_slicePrincipalOrbibundle`.
* `IsLocalDiffeomorph.isInvariantConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm`: the
  slice connection is an invariant connection form.
* `IsLocalDiffeomorph.exists_isInvariantConnectionForm_slicePrincipalOrbibundle`: existence of
  invariant connection forms for locally free actions of compact groups.

## References

* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Sections 5.3 and 5.4.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Lectures 23 and 30 (reduction, and the connection on a level).
-/

public section

noncomputable section

open Bundle CategoryTheory TauCeti TauCeti.PrincipalBundle
open scoped ContDiff Manifold

namespace IsLocalDiffeomorph

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {n : ℕ∞ω}
  {G M X : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  [TopologicalSpace M] [ChartedSpace H' M] [MulAction G M]
  [TopologicalSpace X] [ChartedSpace K X] {σ : X → M}

/-- The **principal orbibundle of a slice presentation**: the trivial bundle with fibre `G` over the
objects `X` of the pullback of `G ⋉ M` along `σ`, on which an arrow `h : x ⟶ y`, an element with
`h • σ x = σ y`, acts by `(x, t) ↦ (y, h t)`
(`IsLocalDiffeomorph.diffeomorphProd_slicePrincipalOrbibundle_act`). -/
def slicePrincipalOrbibundle [LieGroup I n G]
    (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    PrincipalOrbibundle J I n G (Trivial (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G) :=
  haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
  letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  (InducedCategory.labelFunctor G σ).toPrincipalOrbibundle
    (by simpa only [InducedCategory.labelFunctor_map] using
      InducedCategory.contMDiff_label_of_isLocalDiffeomorph_smul hΦ)

section Action

variable [LieGroup I n G]
  (hΦ : IsLocalDiffeomorph (I.prod J) I' n fun p : G × X ↦ p.1 • σ p.2)

/-- An arrow `h : x ⟶ y` of the slice presentation acts on the fibres of its principal orbibundle by
left multiplication with its label. -/
@[simp]
theorem slicePrincipalOrbibundle_act
    {x y : InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)}
    (a : x ⟶ y) (t : G) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    hΦ.slicePrincipalOrbibundle.act a (t : Trivial (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G x) = (a.hom.hom * t : G) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
  let := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  rw [slicePrincipalOrbibundle, Functor.toPrincipalOrbibundle_act,
    InducedCategory.labelFunctor_map]

/-- **The arrows act on the total space as on `X × G`.** Under the diffeomorphism of the total space
with `X × G`, the action of the arrows on the principal orbibundle is the action
`(x, t) ↦ (y, h t)` of `TauCeti.GroupoidAction.instInducedActionCategoryProd`. -/
theorem diffeomorphProd_slicePrincipalOrbibundle_act
    (a : Quiver.Total (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)))
    (v : ManifoldTotalSpace G (Trivial (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G))
    (h : a.left = ManifoldTotalSpace.proj G _ v) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    ManifoldTotalSpace.diffeomorphProd n X G J I
        (hΦ.slicePrincipalOrbibundle.toGroupoidAction.act a v h) =
      GroupoidAction.act (p := sliceBundleProj G σ) a
        (ManifoldTotalSpace.diffeomorphProd n X G J I v)
        (h.trans (congrArg Prod.fst (ManifoldTotalSpace.diffeomorphProd_apply n J I v)).symm) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
  let := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  obtain ⟨⟨x, t⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G (Trivial (InducedCategory
    (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G)).surjective v
  obtain ⟨z, y, a⟩ := a
  obtain rfl : z = x := h.trans (ManifoldTotalSpace.proj_homeomorph G x t)
  rw [PrincipalOrbibundle.toGroupoidAction_act_homeomorph, slicePrincipalOrbibundle_act]
  -- `diffeomorphProd` is stated over `X`, and the objects of the slice presentation are `X` by
  -- definition of `InducedCategory`, so its value at a point is recorded over the objects first.
  have hv (w : InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) (g : G) :
      ManifoldTotalSpace.diffeomorphProd n X G J I (ManifoldTotalSpace.homeomorph G
        (Trivial (InducedCategory (ActionCategory G M)
          fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G) ⟨w, g⟩) = (w, g) :=
    ManifoldTotalSpace.diffeomorphProd_homeomorph n J I _
  refine .trans ?_ (GroupoidAction.act_inducedActionCategoryProd _ _ _).symm
  rw [hv, hv]

/-- The isotropy homomorphism at the point `(x, t)` sends an arrow `h : x ⟶ x` to `t⁻¹ h t`. -/
@[simp]
theorem isotropyHom_slicePrincipalOrbibundle
    {x : InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)}
    (t : G) (f : End x) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    hΦ.slicePrincipalOrbibundle.isotropyHom (t : Trivial (InducedCategory (ActionCategory G M)
      fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G x) f = t⁻¹ * f.asHom.hom.hom * t := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
  let := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
    hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
  rw [slicePrincipalOrbibundle, Functor.isotropyHom_toPrincipalOrbibundle,
    InducedCategory.labelFunctor_map]

/-- **The isotropy acts faithfully on the fibres**: the isotropy homomorphisms of the principal
orbibundle of a slice presentation are injective. -/
theorem injective_isotropyHom_slicePrincipalOrbibundle
    {x : InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)}
    (t : G) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    Function.Injective (hΦ.slicePrincipalOrbibundle.isotropyHom (x := x) (t : Trivial
      (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G x)) := by
  intro f g h
  simp only [isotropyHom_slicePrincipalOrbibundle, mul_left_inj, mul_right_inj] at h
  exact End.ext (InducedCategory.hom_ext (Functor.Elements.hom_ext h))

/-- **The isotropy of the fibre over `x` is the stabilizer of `σ x`**: at the point `(x, 1)` of the
principal orbibundle of a slice presentation, the range of the isotropy homomorphism is the
stabilizer of `σ x` in `G`. -/
theorem range_isotropyHom_slicePrincipalOrbibundle
    (x : InducedCategory (ActionCategory G M) fun x : X ↦ ActionCategory.objEquiv G M (σ x)) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I n
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    Set.range (hΦ.slicePrincipalOrbibundle.isotropyHom (x := x) ((1 : G) : Trivial
      (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x)) G x)) =
      (MulAction.stabilizer G (σ x) : Set G) := by
  ext g
  simp only [Set.mem_range, isotropyHom_slicePrincipalOrbibundle, inv_one, one_mul, mul_one,
    SetLike.mem_coe, MulAction.mem_stabilizer_iff]
  exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ ActionCategory.hom_smul f.asHom.hom,
    fun hg ↦ ⟨End.of ⟨⟨g, hg⟩⟩, rfl⟩⟩

end Action

/-! ### The invariant connection -/

section Connection

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable [IsManifold I' ∞ M] [IsManifold J ∞ X]
  [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [J.Boundaryless]
  [T2Space X] [SecondCountableTopology X] [SecondCountableTopology G]
  [LieGroup I ∞ G] [ContMDiffSMul I I' ∞ G M]
  (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)

/-- **The slice connection is an invariant connection form.** Let `A` be a `𝔤`-valued one-form on
`M` with `A(ξ_M) = -ξ` and `(a • ·)^* A = Ad(a) ∘ A`. Then the slice connection of `A`, read on the
total space of the principal orbibundle of the slice presentation, is an invariant connection form.
The action need not be proper. -/
theorem isInvariantConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm
    (A : SmoothForm I' M E 1)
    (hAξ : ∀ (y : M) (ξ : GroupLieAlgebra I G), A.val y ![fundamentalVectorField I' ξ y] = -ξ)
    (hAg : ∀ a : G, SmoothForm.mpullback (fun y : M ↦ a • y)
        (ContMDiffSMul.contMDiff_const_smul (I := I) a) A =
      SmoothForm.mapCoeff (F := E) (G := E) (Lie.adjointContinuousLinearMap (I := I) a) A) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
    let := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    let : IsLieGroupoid J J (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x)) :=
      hΦ.isLieGroupoid_inducedCategory
    hΦ.slicePrincipalOrbibundle.IsInvariantConnectionForm (I := J)
      (SmoothForm.mpullback (ManifoldTotalSpace.diffeomorphProd ∞ X G J I)
        (ManifoldTotalSpace.diffeomorphProd ∞ X G J I).contMDiff
        (sliceConnectionForm I G σ (contMDiff_of_contMDiff_smul_slice hΦ.contMDiff) A)) := by
  intro _ _ _
  have hσ := contMDiff_of_contMDiff_smul_slice hΦ.contMDiff
  have hA := isConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm hσ A hAξ hAg
  rw [sliceConnectionForm_def, SmoothForm.mpullback_mpullback] at hA ⊢
  refine ContMDiff.isInvariantConnectionForm_mpullback _ (fun a v h ↦ ?_) A hA
  exact (congrArg (sliceBundleMap σ) (hΦ.diffeomorphProd_slicePrincipalOrbibundle_act a v h)).trans
    (sliceBundleMap_act a _ _)

/-- **Invariant connections for locally free actions.** Let a compact Lie group `G` act smoothly on
`M` with trivial isotropy algebras. Then the principal orbibundle of every slice presentation of the
action carries an invariant connection form. -/
theorem exists_isInvariantConnectionForm_slicePrincipalOrbibundle
    [CompactSpace G] [FiniteDimensional ℝ E'] [T2Space M] [SigmaCompactSpace M]
    (h : ∀ x, (InfinitesimalAction.fundamental I G I' M).isotropy x = ⊥) :
    haveI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    haveI : ContinuousSMul G M := ContMDiffSMul.continuousSMul (I := I) (I' := I') ∞
    let := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    let : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    let : IsLieGroupoid J J (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x)) :=
      hΦ.isLieGroupoid_inducedCategory
    ∃ A, hΦ.slicePrincipalOrbibundle.IsInvariantConnectionForm (I := J) A := by
  intro _ _ _
  obtain ⟨A, hAg, hAξ⟩ :=
    exists_mpullback_smul_eq_mapCoeff_and_apply_fundamentalVectorField_eq_neg h
  exact ⟨_, hΦ.isInvariantConnectionForm_mpullback_diffeomorphProd_sliceConnectionForm A hAξ hAg⟩

end Connection

end IsLocalDiffeomorph
