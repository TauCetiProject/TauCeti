/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.PrincipalBundle
public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.Action
public import TauCeti.Geometry.Manifold.Groupoid.Bibundle
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# The Morita bibundle of a slice presentation

Let a group `G` act on `M` and let `σ : X → M` be a map. The pullback `Γ` of the action groupoid
`G ⋉ M` along `σ`, Mathlib's induced category
`CategoryTheory.InducedCategory (ActionCategory G M) σ`, has the points of `X` as objects and the
elements `h ∈ G` with `h • σ x = σ y` as arrows from `x` to `y`. Its principal bundle is
`P = X × G` (`TauCeti.Geometry.Manifold.Etale.Proper.Slice.PrincipalBundle`): an arrow
`h : x ⟶ y` acts by `(x, t) ↦ (y, h t)` along the projection `(x, t) ↦ x`
(`TauCeti.GroupoidAction.instInducedActionCategoryProd`), and the map
`π : (x, t) ↦ t⁻¹ • σ x` to `M` (`TauCeti.sliceBundleMap`) is invariant.

This file shows that `P` is a bibundle between `Γ` and `G ⋉ M`, principal on both sides: the
Morita bibundle between the slice presentation and the action groupoid. The action groupoid
`G ⋉ M` acts on `P` along `π`: the arrow labelled `k` with source `t⁻¹ • σ x` sends `(x, t)` to
`(x, t k⁻¹)`, which lies over its target `k • t⁻¹ • σ x`
(`TauCeti.GroupoidAction.instActionCategoryProd`). This is the right action `(x, t) · k = (x, t k)`
of `G` on `P`, written as a left action (`TauCeti.sliceBundleMulAction`), for which `π` is
equivariant (`TauCeti.sliceBundleMapHom`); so it is the action of `G ⋉ M` on an equivariant map,
`TauCeti.GroupoidAction.instActionCategory`. The two actions commute
(`TauCeti.GroupoidAction.isBibundle_inducedActionCategoryProd_actionCategoryProd`), and each is
principal over the anchor of the other:

* two points of `P` with the same image under `π` are related by exactly one arrow of `Γ`, the
  arrow `t' t⁻¹ : x ⟶ x'` from `(x, t)` to `(x', t')`
  (`TauCeti.GroupoidAction.isPrincipal_inducedActionCategoryProd`);
* two points of `P` over the same object `x` are related by exactly one arrow of `G ⋉ M`, the
  arrow labelled `t'⁻¹ t` from `(x, t)` to `(x, t')`
  (`TauCeti.GroupoidAction.isPrincipal_actionCategoryProd`).

These are algebraic statements about any action and any map `σ`. Now let a Lie group `G` act
smoothly on a manifold `M`, and let the slice map `(h, y) ↦ h • σ y` be a smooth local
diffeomorphism `G × X → M`. Give `Γ` the charts of `X` pulled back along its source, and `G ⋉ M`
the product charts of labels and sources. Then both actions are principal in the sense of Lie
groupoids:

* `G ⋉ M` acts smoothly on `P` (`TauCeti.isLieGroupoidAction_actionCategoryProd`), principally over
  the projection to the objects of `Γ`, a surjective submersion
  (`TauCeti.isPrincipalLieGroupoidAction_actionCategoryProd`);
* when the slices meet every orbit, `Γ` acts principally over `π`, a surjective local
  diffeomorphism (`TauCeti.isPrincipalLieGroupoidAction_inducedActionCategoryProd`).

Smoothness of the action of `Γ`, and the Lie groupoid structure of `Γ` itself, need the action of
`G` on `M` to be proper (`TauCeti.isLieGroupoidAction_inducedActionCategoryProd`). For a proper
action these are the ingredients of a Morita equivalence between the slice presentation of the
orbit space `M ⧸ G` and the action groupoid `G ⋉ M`: two commuting smooth actions on `P`, each
principal over the anchor of the other. Tau Ceti does not yet package them as a single Morita
equivalence. The arrows of `Γ` are all the elements of `G` carrying one slice point to another,
including those acting trivially on the slices, and the isotropy groups on both sides are the
stabilizers of the points of `M`.

## Main definitions

* `TauCeti.sliceBundleMulAction`: the right action of `G` on `X × G`, written as a left action.
* `TauCeti.sliceBundleMapHom`: the map `π`, equivariant for this action.
* `TauCeti.GroupoidAction.instActionCategoryProd`: the action of `G ⋉ M` on `X × G` along `π`.

## Main results

* `TauCeti.GroupoidAction.isBibundle_inducedActionCategoryProd_actionCategoryProd`: the actions of
  `Γ` and of `G ⋉ M` on `X × G` commute.
* `TauCeti.GroupoidAction.isPrincipal_inducedActionCategoryProd`: the action of `Γ` is principal
  over `π`.
* `TauCeti.GroupoidAction.isPrincipal_actionCategoryProd`: the action of `G ⋉ M` is principal over
  the projection to the objects of `Γ`.
* `TauCeti.isLieGroupoidAction_actionCategoryProd`: the action of `G ⋉ M` is smooth.
* `TauCeti.isPrincipalLieGroupoidAction_actionCategoryProd`,
  `TauCeti.isPrincipalLieGroupoidAction_inducedActionCategoryProd`: the two actions are principal
  actions of Lie groupoids.

## References

* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Section 2 (the étale groupoid of a
  locally free proper action, built from slices, and its Morita equivalence with the action
  groupoid).
* I. Moerdijk and J. Mrčun, *Introduction to foliations and Lie groupoids*, Sections 5.4 and 5.7
  (Morita equivalence and principal bundles over Lie groupoids).
-/

public section

open CategoryTheory Function Module
open scoped Manifold ContDiff

namespace TauCeti

variable {G M X : Type*} [Group G] [MulAction G M] {σ : X → M}

/-! ### The action of `G ⋉ M` on `X × G` -/

variable (G X) in
/-- The right action `(x, t) · k = (x, t k)` of `G` on the principal bundle `X × G`, written as the
left action `k • (x, t) = (x, t k⁻¹)`. It is not an instance: `X × G` carries other actions of
`G`, such as left multiplication on the second factor. -/
abbrev sliceBundleMulAction : MulAction G (X × G) where
  smul k q := (q.1, q.2 * k⁻¹)
  one_smul q := Prod.ext rfl ((congrArg (q.2 * ·) inv_one).trans (mul_one q.2))
  mul_smul k k' q := Prod.ext rfl
    ((congrArg (q.2 * ·) (mul_inv_rev k k')).trans (mul_assoc q.2 k'⁻¹ k⁻¹).symm)

/-- The element `k` acts on `(x, t)` by `(x, t k⁻¹)`. -/
@[simp]
theorem sliceBundleMulAction_smul (k : G) (q : X × G) :
    letI := sliceBundleMulAction G X
    k • q = (q.1, q.2 * k⁻¹) :=
  (rfl)

variable (G σ) in
/-- The map `(x, t) ↦ t⁻¹ • σ x` is equivariant for the right action of `G` on `X × G`
(`TauCeti.sliceBundleMulAction`): `(t k⁻¹)⁻¹ • σ x = k • t⁻¹ • σ x`. -/
@[expose]
def sliceBundleMapHom :
    letI := sliceBundleMulAction G X
    X × G →[G] M :=
  letI := sliceBundleMulAction G X
  { toFun := sliceBundleMap σ
    map_smul' k q := by rw [sliceBundleMulAction_smul, sliceBundleMap_mk_mul, inv_inv]; rfl }

@[simp]
theorem coe_sliceBundleMapHom :
    letI := sliceBundleMulAction G X
    ⇑(sliceBundleMapHom G σ) = sliceBundleMap σ :=
  (rfl)

namespace GroupoidAction

variable (σ) in
/-- **The action groupoid acts on the principal bundle of a slice presentation.** The action
groupoid `G ⋉ M` acts on `X × G` along the map `(x, t) ↦ t⁻¹ • σ x`: the arrow labelled `k` with
source `t⁻¹ • σ x` sends `(x, t)` to `(x, t k⁻¹)`. This is the action of `G ⋉ M` on the
equivariant map `TauCeti.sliceBundleMapHom` (`TauCeti.GroupoidAction.instActionCategory`), for the
right action `(x, t) · k = (x, t k)` written as a left action. -/
instance instActionCategoryProd :
    GroupoidAction (ActionCategory G M)
      fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q) :=
  letI := sliceBundleMulAction G X
  instActionCategory (sliceBundleMapHom G σ)

/-- The arrow labelled `k` sends `(x, t)` to `(x, t k⁻¹)`. -/
@[simp]
theorem act_actionCategoryProd (a : Quiver.Total (ActionCategory G M)) (q : X × G)
    (h : a.left = ActionCategory.objEquiv G M (sliceBundleMap σ q)) :
    act (p := fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q)) a q h =
      (q.1, q.2 * a.hom.hom⁻¹) :=
  letI := sliceBundleMulAction G X
  (act_actionCategory (sliceBundleMapHom G σ) a q h).trans (sliceBundleMulAction_smul _ q)

/-- **The principal bundle of a slice presentation is a bibundle.** The actions of the arrows of
the pullback of `G ⋉ M` along `σ`, along the projection `(x, t) ↦ x`, and of `G ⋉ M`, along the
map `(x, t) ↦ t⁻¹ • σ x`, commute: each preserves the anchor of the other, and
`(y, h (t k⁻¹)) = (y, (h t) k⁻¹)`. -/
theorem isBibundle_inducedActionCategoryProd_actionCategoryProd :
    IsBibundle (sliceBundleProj G σ)
      fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q) where
  apply_act_left a q h := congrArg (ActionCategory.objEquiv G M) (sliceBundleMap_act a q h)
  apply_act_right _ _ _ := by simp
  act_act _ _ _ _ _ := Prod.ext rfl (mul_assoc _ _ _).symm

/-- **The arrows of a slice presentation act principally over the map to `M`.** Two points
`(x, t)` and `(x', t')` of `X × G` with `t⁻¹ • σ x = t'⁻¹ • σ x'` are related by exactly one arrow
of the pullback of `G ⋉ M` along `σ`, the arrow `t' t⁻¹ : x ⟶ x'`. -/
theorem isPrincipal_inducedActionCategoryProd :
    IsPrincipal (sliceBundleProj G σ) (sliceBundleMap σ : X × G → M) where
  apply_act := sliceBundleMap_act
  existsUnique_act_eq {q q'} hq := by
    obtain ⟨a, ha, rfl⟩ := sliceBundleMap_eq_sliceBundleMap_iff.1 hq
    refine ⟨a, ⟨ha, rfl⟩, fun b ⟨hb, hba⟩ ↦ ?_⟩
    -- `b` and `a` have the same source `q.1`, and carry `q` to the same point.
    have hr : b.right = a.right := congrArg Prod.fst hba
    have hh : b.hom.hom.hom * q.2 = a.hom.hom.hom * q.2 := congrArg Prod.snd hba
    exact ActionCategory.inducedCategory_total_ext (hb.trans ha.symm) hr (mul_right_cancel hh)

/-- The arrow of the pullback of `G ⋉ M` along `σ` carrying `(x, t)` to `(x', t')` is labelled
`t' t⁻¹`. -/
@[simp]
theorem isPrincipal_inducedActionCategoryProd_div_hom {q q' : X × G}
    (hq : sliceBundleMap σ q = sliceBundleMap σ q') :
    (isPrincipal_inducedActionCategoryProd.div hq).hom.hom.hom = q'.2 * q.2⁻¹ := by
  have h : (isPrincipal_inducedActionCategoryProd.div hq).hom.hom.hom * q.2 = q'.2 :=
    congrArg Prod.snd (isPrincipal_inducedActionCategoryProd.act_div hq)
  exact eq_mul_inv_of_mul_eq h

/-- The arrow of `G ⋉ M` labelled `t'⁻¹ t` with source `t⁻¹ • σ x` carries `(x, t)` to `(x, t')`. -/
private theorem act_totalEquiv_symm_eq {q q' : X × G}
    (hq : sliceBundleProj G σ q = sliceBundleProj G σ q') :
    act (p := fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q))
      ((ActionCategory.totalEquiv G M).symm (q'.2⁻¹ * q.2, sliceBundleMap σ q)) q
      (ActionCategory.totalEquiv_symm_apply_left _) = q' := by
  rw [act_actionCategoryProd, ActionCategory.totalEquiv_symm_apply_hom_hom]
  exact Prod.ext (by simpa [sliceBundleProj_apply] using hq) (by group)

/-- **`G ⋉ M` acts principally over the projection to the objects.** Two points `(x, t)` and
`(x, t')` of `X × G` over the same object are related by exactly one arrow of `G ⋉ M`, the arrow
labelled `t'⁻¹ t` with source `t⁻¹ • σ x`. -/
theorem isPrincipal_actionCategoryProd :
    IsPrincipal (fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q))
      (sliceBundleProj G σ) where
  apply_act _ _ _ := by simp
  existsUnique_act_eq {q q'} hq := by
    refine ⟨(ActionCategory.totalEquiv G M).symm (q'.2⁻¹ * q.2, sliceBundleMap σ q),
      ⟨ActionCategory.totalEquiv_symm_apply_left _, act_totalEquiv_symm_eq hq⟩,
      fun b ⟨hb, hbq⟩ ↦ ?_⟩
    · -- `b` has source `t⁻¹ • σ x`, and its label `k` satisfies `t k⁻¹ = t'`.
      have hk : q.2 * b.hom.hom⁻¹ = q'.2 := congrArg Prod.snd hbq
      refine (ActionCategory.totalEquiv G M).eq_symm_apply.2 (Prod.ext ?_ ?_)
      · rw [ActionCategory.totalEquiv_apply, ← hk]
        group
      · rw [ActionCategory.totalEquiv_apply]
        exact (congrArg ActionCategory.back hb).trans (ActionCategory.coe_back _)

/-- The arrow of `G ⋉ M` carrying `(x, t)` to `(x, t')` is labelled `t'⁻¹ t` and has source
`t⁻¹ • σ x`. -/
@[simp]
theorem isPrincipal_actionCategoryProd_div {q q' : X × G}
    (hq : sliceBundleProj G σ q = sliceBundleProj G σ q') :
    isPrincipal_actionCategoryProd.div hq =
      (ActionCategory.totalEquiv G M).symm (q'.2⁻¹ * q.2, sliceBundleMap σ q) :=
  ((isPrincipal_actionCategoryProd.eq_div_iff hq).2
    ⟨ActionCategory.totalEquiv_symm_apply_left _, act_totalEquiv_symm_eq hq⟩).symm

end GroupoidAction

/-! ### Smoothness -/

section Smooth

open ActionGroupoid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [ContMDiffSMul I I' ∞ G M]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F] [J.Boundaryless]
  [IsManifold J ∞ X] in
/-- The right action `k • (x, t) = (x, t k⁻¹)` of a Lie group `G` on `X × G`
(`TauCeti.sliceBundleMulAction`) is smooth. -/
theorem contMDiffSMul_sliceBundleMulAction :
    letI := sliceBundleMulAction G X
    ContMDiffSMul I (J.prod I) ∞ G (X × G) := by
  let := sliceBundleMulAction G X
  refine ⟨?_⟩
  simp only [sliceBundleMulAction_smul]
  exact (contMDiff_fst.comp contMDiff_snd).prodMk
    ((contMDiff_snd.comp contMDiff_snd).mul contMDiff_fst.inv)

/-- **`G ⋉ M` acts smoothly on the principal bundle.** If a Lie group `G` acts smoothly on `M` and
`σ` is smooth, the action of the Lie action groupoid `G ⋉ M`, with the product charts of labels and
sources, on `X × G` along `(x, t) ↦ t⁻¹ • σ x` is smooth: the arrow labelled `k` acts by
`(x, t) ↦ (x, t k⁻¹)`. This is `TauCeti.ActionGroupoid.isLieGroupoidAction` for the smooth
equivariant map `TauCeti.sliceBundleMapHom`. -/
theorem isLieGroupoidAction_actionCategoryProd [T2Space M] [SecondCountableTopology G]
    [SecondCountableTopology M] (hσ : ContMDiff J I' ∞ σ) :
    IsLieGroupoidAction I' (I.prod I') (J.prod I)
      fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q) :=
  letI := sliceBundleMulAction G X
  haveI := contMDiffSMul_sliceBundleMulAction (I := I) (J := J) (G := G) (X := X)
  ActionGroupoid.isLieGroupoidAction I I' (sliceBundleMapHom G σ) (contMDiff_sliceBundleMap hσ)

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] in
/-- **`G ⋉ M` acts principally over the projection to the objects.** If a Lie group `G` acts
smoothly on `M` and `σ` is smooth, the action of `G ⋉ M`, with the product charts of labels and
sources, on `X × G` along `(x, t) ↦ t⁻¹ • σ x` is principal over the projection `(x, t) ↦ x` to the
objects of the pullback of `G ⋉ M` along `σ`, a surjective submersion. The arrow carrying `(x, t)`
to `(x, t')` is labelled `t'⁻¹ t` and has source `t⁻¹ • σ x`. -/
theorem isPrincipalLieGroupoidAction_actionCategoryProd (hσ : ContMDiff J I' ∞ σ) :
    IsPrincipalLieGroupoidAction (I.prod I') (J.prod I) J
      (fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q))
      (sliceBundleProj G σ) := by
  have hs := isSubmersion_sliceBundleProj (I := I) (J := J) (n := ∞) (G := G) σ
  refine ⟨GroupoidAction.isPrincipal_actionCategoryProd,
    fun x ↦ ⟨(x, 1), sliceBundleProj_apply σ (x, 1)⟩, hs, ?_⟩
  let := hs.fiberPairsChartedSpace (by simp)
  have hemb := (hs.isSmoothEmbedding_coe_fiberPairs (by simp)).contMDiff
  -- The arrow is the one with product coordinates `(t'⁻¹ t, t⁻¹ • σ x)`.
  simp only [GroupoidAction.isPrincipal_actionCategoryProd_div,
    ← arrowDiffeomorph_symm_apply I I' ∞]
  exact (arrowDiffeomorph I I' ∞ G M).symm.contMDiff.comp
    ((((contMDiff_snd.comp hemb.snd).inv).mul (contMDiff_snd.comp hemb.fst)).prodMk
      ((contMDiff_sliceBundleMap hσ).comp hemb.fst))

omit [ContMDiffSMul I I' ∞ G M] in
/-- **The arrows of a slice presentation act principally over the map to `M`.** Let a Lie group
`G` act smoothly on `M`, let the slice map `(h, y) ↦ h • σ y` be a smooth local diffeomorphism
`G × X → M`, and let every orbit meet the image of `σ`. Give the total arrows of the pullback of
`G ⋉ M` along `σ` the charts of `X` pulled back along the source. Then the action of its arrows on
`X × G`, along the projection `(x, t) ↦ x`, is principal over `(x, t) ↦ t⁻¹ • σ x`, a surjective
local diffeomorphism. The arrow carrying `(x, t)` to `(x', t')` is `t' t⁻¹ : x ⟶ x'`. -/
theorem isPrincipalLieGroupoidAction_inducedActionCategoryProd
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hsurj : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    letI : IsManifold J ∞ (Quiver.Total (InducedCategory (ActionCategory G M)
        fun x : X ↦ ActionCategory.objEquiv G M (σ x))) :=
      (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
        hΦ.isLocalHomeomorph).isManifold_chartedSpaceComap
    IsPrincipalLieGroupoidAction J (J.prod I) I' (sliceBundleProj G σ) (sliceBundleMap σ) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  set hs := InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul hΦ.isLocalHomeomorph
  let := hs.chartedSpaceComap (H := K)
  have hσ := contMDiff_of_contMDiff_smul_slice hΦ.contMDiff
  have hπ := (isLocalDiffeomorph_sliceBundleMap hΦ).isSubmersion (by simp)
  refine ⟨GroupoidAction.isPrincipal_inducedActionCategoryProd,
    surjective_sliceBundleMap_iff.2 hsurj, hπ, ?_⟩
  let := hπ.fiberPairsChartedSpace (by simp)
  have hemb := (hπ.isSmoothEmbedding_coe_fiberPairs (by simp)).contMDiff
  -- An arrow is smooth for the pulled-back charts when it is continuous and its source is smooth.
  refine hs.contMDiff_chartedSpaceComap_iff.2 ⟨?_, ?_⟩
  · -- The arrow carrying `(x, t)` to `(x', t')` is the point `((t t'⁻¹, x'), x)` of the fibre
    -- product of the slice map with `σ`.
    refine (InducedCategory.totalHomeomorphPullbackSMul σ hσ.continuous).comp_continuous_iff.1
      (continuous_induced_rng.2 ?_)
    have h (z : {z : (X × G) × (X × G) // sliceBundleMap σ z.1 = sliceBundleMap σ z.2}) :
        ((InducedCategory.totalHomeomorphPullbackSMul σ hσ.continuous)
          (GroupoidAction.isPrincipal_inducedActionCategoryProd.div z.property) : (G × X) × X) =
          (((z.val.2.2 * z.val.1.2⁻¹)⁻¹, z.val.2.1), z.val.1.1) := by
      simp [GroupoidAction.IsPrincipal.div_left, GroupoidAction.IsPrincipal.div_right,
        sliceBundleProj_apply]
    simp only [Function.comp_def, h]
    fun_prop
  · -- The source of the arrow carrying `(x, t)` to `(x', t')` is `x`.
    have h : (Quiver.Total.left ∘ fun z : {z : (X × G) × (X × G) //
        sliceBundleMap σ z.1 = sliceBundleMap σ z.2} ↦
          GroupoidAction.isPrincipal_inducedActionCategoryProd.div z.property) =
        fun z ↦ z.val.1.1 :=
      funext fun z ↦ (GroupoidAction.isPrincipal_inducedActionCategoryProd.div_left
        z.property).trans (sliceBundleProj_apply σ _)
    rw [h]
    exact contMDiff_fst.comp hemb.fst

end Smooth

end TauCeti
