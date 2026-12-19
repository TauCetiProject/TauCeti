/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Bibundle
public import TauCeti.Geometry.Manifold.Etale.Proper.Slice.PrincipalBundle
public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.Action
public import TauCeti.Geometry.Manifold.GroupAction.ActionGroupoid.Lie.Basic
public import TauCeti.Geometry.Manifold.Groupoid.Bibundle
import TauCeti.Geometry.Manifold.Submersion.Split

/-!
# The Morita bibundle of a slice presentation

Let a group `G` act on `M` and let `σ : X → M` be a map. The pullback `Γ_σ` of the action groupoid
`G ⋉ M` along `σ`, the induced category `CategoryTheory.InducedCategory (ActionCategory G M) σ`,
has the points of `X` as objects and the elements `h ∈ G` with `h • σ x = σ y` as arrows from `x`
to `y`. Its arrows act on the principal bundle `P = X × G`, an arrow `h : x ⟶ y` sending `(x, t)`
to `(y, h t)` (`TauCeti.GroupoidAction.instInducedActionCategoryProd`), and the map
`π : P → M`, `(x, t) ↦ t⁻¹ • σ x` (`TauCeti.sliceBundleMap`), is invariant.

This file shows that `P` is a bibundle between `Γ_σ` and `G ⋉ M` which is principal on both sides,
the Morita bibundle comparing the slice presentation of `M ⧸ G` with the action groupoid.

* **The action groupoid acts on `P` along `π`.** The arrow of `G ⋉ M` from `z` to `g • z` sends a
  point `(x, t)` over `z` to `(x, t g⁻¹)`, which lies over `g • z`
  (`TauCeti.GroupoidAction.instActionCategorySliceBundleMap`). This is the right action
  `(x, t) · k = (x, t k)` of `G` on `P`, written as a left action (`TauCeti.sliceBundleMulAction`),
  for which `π` is equivariant (`TauCeti.sliceBundleMapHom`); so it is the action of `G ⋉ M` on an
  equivariant map, `TauCeti.GroupoidAction.instActionCategory`.
* **The two actions commute** (`TauCeti.GroupoidAction.isBibundle_sliceBundleProj_sliceBundleMap`):
  `Γ_σ` multiplies the group coordinate on the left and `G ⋉ M` on the right, each preserving the
  other's anchor.
* **The action of `Γ_σ` is principal over `π`**
  (`TauCeti.GroupoidAction.isPrincipal_inducedActionCategoryProd`): two points of `P` with the
  same image in `M` are related by exactly one arrow, the arrow from `x` to `y` labelled `s t⁻¹`
  carrying `(x, t)` to `(y, s)`.
* **The action of `G ⋉ M` is principal over the projection `P → X`**
  (`TauCeti.GroupoidAction.isPrincipal_actionCategory_sliceBundleMap`): two points `(x, t)` and
  `(x, s)` over the same object are related by exactly one arrow, the one labelled `s⁻¹ t` out of
  `π (x, t)`.

So `P` is a biprincipal bibundle, in the sense of `TauCeti.GroupoidAction.IsBibundle` and
`TauCeti.GroupoidAction.IsPrincipal`, between the slice presentation and the action groupoid.
Principality over `π` needs no hypothesis; for `π` to be onto, as a principal bundle requires,
the slices must meet every orbit (`TauCeti.surjective_sliceBundleMap_iff`).

**Smoothness.** Let `G` be a Lie group acting smoothly on `M`. With the product atlas of labels and
sources on the arrows of the Lie groupoid `G ⋉ M`, its action on `P` is smooth
(`TauCeti.isLieGroupoidAction_actionCategory_sliceBundleMap`) and principal over the projection
`P → X`, a surjective submersion: the arrow carrying `(x, t)` to `(x, s)` depends smoothly on the
pair (`TauCeti.isPrincipalLieGroupoidAction_actionCategory_sliceBundleMap`). If the slice map
`(h, y) ↦ h • σ y` is a smooth local diffeomorphism `G × X → M` and the slices meet every orbit,
the action of `Γ_σ` on `P` is principal over `π`, a surjective submersion, and the arrow carrying
one point of a fibre of `π` to another depends smoothly on the pair
(`TauCeti.isPrincipalLieGroupoidAction_inducedActionCategoryProd`). When the action of `G` is
moreover continuous and proper, `Γ_σ` is a proper étale Lie groupoid acting smoothly on `P`
(`TauCeti.isLieGroupoidAction_inducedActionCategoryProd`). So `P` is then a principal bundle over
`M` for `Γ_σ` and a principal bundle over `X` for `G ⋉ M`, with commuting actions: the Morita
equivalence between the slice presentation of the orbit space `M ⧸ G` and the action groupoid.
The slice presentation of a locally free level of a moment map is an instance.

## Main definitions

* `TauCeti.sliceBundleMulAction`: the right action of `G` on `X × G`, written as a left action.
* `TauCeti.sliceBundleMapHom`: the map `π`, equivariant for this action.
* `TauCeti.GroupoidAction.instActionCategorySliceBundleMap`: the action of `G ⋉ M` on `P` along
  `π`.

## Main results

* `TauCeti.GroupoidAction.isPrincipal_inducedActionCategoryProd`: the arrows of the slice
  presentation act principally over `π`.
* `TauCeti.GroupoidAction.isPrincipal_actionCategory_sliceBundleMap`: the arrows of `G ⋉ M` act
  principally over the projection to `X`.
* `TauCeti.GroupoidAction.isBibundle_sliceBundleProj_sliceBundleMap`: the two actions commute.
* `TauCeti.isLieGroupoidAction_actionCategory_sliceBundleMap`: the action of `G ⋉ M` on `P` is
  smooth.
* `TauCeti.isPrincipalLieGroupoidAction_inducedActionCategoryProd`,
  `TauCeti.isPrincipalLieGroupoidAction_actionCategory_sliceBundleMap`: both actions are smoothly
  principal.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Sections 5.4 and 5.7 (principal
  bundles and Morita equivalence of Lie groupoids).
* I. Moerdijk, *Orbifolds as groupoids: an introduction*, Contemp. Math. 310 (2002), Section 2
  (the étale groupoid of a locally free proper action, built from slices, and its Morita
  equivalence with the action groupoid).
-/

public section

open CategoryTheory Function
open scoped Manifold ContDiff

namespace TauCeti

section MulAction

variable {G M X : Type*} [Group G] [MulAction G M] {σ : X → M}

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

end MulAction

namespace GroupoidAction

variable {G M X : Type*} [Group G] [MulAction G M] {σ : X → M}

/-! ### The action of the slice presentation -/

/-- **The arrows of a slice presentation act principally over `π`.** Two points `(x, t)` and
`(y, s)` of `X × G` with `t⁻¹ • σ x = s⁻¹ • σ y` are related by exactly one arrow, the arrow from
`x` to `y` labelled `s t⁻¹`. -/
theorem isPrincipal_inducedActionCategoryProd :
    IsPrincipal (sliceBundleProj G σ) (sliceBundleMap σ) where
  apply_act := sliceBundleMap_act
  existsUnique_act_eq {q q'} hqq' := by
    obtain ⟨a, ha, rfl⟩ := sliceBundleMap_eq_sliceBundleMap_iff.1 hqq'
    refine ⟨a, ⟨ha, rfl⟩, fun b ⟨hb, hbq⟩ ↦ ?_⟩
    -- An arrow out of `x` carrying `(x, t)` to `(y, s)` ends at `y` and is labelled `s t⁻¹`, and
    -- an arrow of the slice presentation is determined by its endpoints and its label.
    have hr : b.right = a.right := congrArg Prod.fst hbq
    have hh : b.hom.hom.hom * q.2 = a.hom.hom.hom * q.2 := congrArg Prod.snd hbq
    exact ActionCategory.inducedCategory_total_ext (hb.trans ha.symm) hr (mul_right_cancel hh)

/-- The arrow of the slice presentation carrying `(x, t)` to `(y, s)` is labelled `s t⁻¹`. -/
@[simp]
theorem isPrincipal_inducedActionCategoryProd_div_hom {q q' : X × G}
    (h : sliceBundleMap σ q = sliceBundleMap σ q') :
    (isPrincipal_inducedActionCategoryProd.div h).hom.hom.hom = q'.2 * q.2⁻¹ := by
  have hq : (isPrincipal_inducedActionCategoryProd.div h).hom.hom.hom * q.2 = q'.2 :=
    congrArg Prod.snd (isPrincipal_inducedActionCategoryProd.act_div h)
  exact eq_mul_inv_of_mul_eq hq

/-! ### The action of the action groupoid -/

variable (σ) in
/-- **The action groupoid acts on the principal bundle of a slice presentation.** The arrow of
`G ⋉ M` labelled `g`, from `z` to `g • z`, sends a point `(x, t)` of `X × G` lying over `z`,
`t⁻¹ • σ x = z`, to `(x, t g⁻¹)`, which lies over `g • z`. This is the right action
`(x, t) · k = (x, t k)` of `G`, written as a left action of `G ⋉ M` along `π`: the action of
`G ⋉ M` on the equivariant map `TauCeti.sliceBundleMapHom`
(`TauCeti.GroupoidAction.instActionCategory`). -/
instance instActionCategorySliceBundleMap :
    GroupoidAction (ActionCategory G M)
      fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q) :=
  letI := sliceBundleMulAction G X
  instActionCategory (sliceBundleMapHom G σ)

/-- The arrow of `G ⋉ M` labelled `g` sends `(x, t)` to `(x, t g⁻¹)`. -/
@[simp]
theorem act_actionCategory_sliceBundleMap (a : Quiver.Total (ActionCategory G M)) (q : X × G)
    (h : a.left = ActionCategory.objEquiv G M (sliceBundleMap σ q)) :
    act (p := fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q)) a q h =
      (q.1, q.2 * (a.hom.hom : G)⁻¹) :=
  letI := sliceBundleMulAction G X
  (act_actionCategory (sliceBundleMapHom G σ) a q h).trans (sliceBundleMulAction_smul _ q)

/-- **The arrows of `G ⋉ M` act principally over the projection to `X`.** Two points `(x, t)` and
`(x, s)` over the same object are related by exactly one arrow of `G ⋉ M`, the arrow labelled
`s⁻¹ t` out of `π (x, t) = t⁻¹ • σ x`. -/
theorem isPrincipal_actionCategory_sliceBundleMap :
    IsPrincipal (fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q))
      (sliceBundleProj G σ) where
  apply_act _ _ _ := rfl
  existsUnique_act_eq {q q'} hqq' := by
    refine ⟨(ActionCategory.totalEquiv G M).symm (q'.2⁻¹ * q.2, sliceBundleMap σ q),
      ⟨ActionCategory.totalEquiv_symm_apply_left _, Prod.ext hqq' ?_⟩, fun b ⟨hb, hbq⟩ ↦ ?_⟩
    · simp
    -- An arrow out of `π q` carrying `q` to `q'` is labelled `q'.2⁻¹ q.2`.
    simp only [act_actionCategory_sliceBundleMap, Prod.ext_iff] at hbq
    refine (ActionCategory.totalEquiv G M).injective ?_
    rw [Equiv.apply_symm_apply, ActionCategory.totalEquiv_apply]
    refine Prod.ext ?_ ((congrArg ActionCategory.back hb).trans (ActionCategory.coe_back _))
    rw [← hbq.2, mul_inv_rev, inv_inv, inv_mul_cancel_right]

/-- The arrow of `G ⋉ M` carrying `(x, t)` to `(x, s)` is the arrow labelled `s⁻¹ t` out of
`π (x, t)`. -/
@[simp]
theorem isPrincipal_actionCategory_sliceBundleMap_div {q q' : X × G}
    (h : sliceBundleProj G σ q = sliceBundleProj G σ q') :
    isPrincipal_actionCategory_sliceBundleMap.div h =
      (ActionCategory.totalEquiv G M).symm (q'.2⁻¹ * q.2, sliceBundleMap σ q) := by
  refine ((isPrincipal_actionCategory_sliceBundleMap.eq_div_iff h).2
    ⟨ActionCategory.totalEquiv_symm_apply_left _, Prod.ext h ?_⟩).symm
  simp

/-- **The principal bundle of a slice presentation is a bibundle.** The arrows of the slice
presentation and of `G ⋉ M` act on `X × G` on the left and on the right of the group coordinate,
each preserving the other's anchor, so the two actions commute. -/
theorem isBibundle_sliceBundleProj_sliceBundleMap :
    IsBibundle (sliceBundleProj G σ)
      fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q) where
  apply_act_left a q h := congrArg (ActionCategory.objEquiv G M) (sliceBundleMap_act a q h)
  apply_act_right _ _ _ := rfl
  act_act a b q ha hb := by
    simp only [act_actionCategory_sliceBundleMap]
    rw [act_inducedActionCategoryProd a q ha,
      act_inducedActionCategoryProd a (q.1, q.2 * (b.hom.hom : G)⁻¹) ha, mul_assoc]

end GroupoidAction

/-! ### Smoothness -/

section Smooth

variable {G M X : Type*} [Group G] [MulAction G M] {σ : X → M}
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M]
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X]

/-- **The slice presentation acts principally on its principal bundle.** Let `G` be a Lie group,
let the slice map `(h, y) ↦ h • σ y` be a smooth local diffeomorphism `G × X → M`, and let every
orbit meet the image of `σ`. Give the total arrows of the pullback `Γ_σ` of `G ⋉ M` along `σ` the
charts of `X` pulled back along the source. Then the action of the arrows of `Γ_σ` on `X × G` is
principal over the surjective submersion `π (x, t) = t⁻¹ • σ x`: the arrow carrying `(x, t)` to a
point `(y, s)` of the same fibre, labelled `s t⁻¹`, depends smoothly on the pair. When `G` acts
properly, `Γ_σ` is a proper étale Lie groupoid
(`CategoryTheory.InducedCategory.isProperEtaleGroupoid_of_isLocalDiffeomorph_smul`) and this action
is smooth (`TauCeti.isLieGroupoidAction_inducedActionCategoryProd`). -/
theorem isPrincipalLieGroupoidAction_inducedActionCategoryProd
    (hΦ : IsLocalDiffeomorph (I.prod J) I' ∞ fun p : G × X ↦ p.1 • σ p.2)
    (hsurj : ∀ y : M, ∃ g : G, ∃ x : X, g • σ x = y) :
    haveI := topologicalGroup_of_lieGroup I ∞ (G := G)
    letI := (InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul
      hΦ.isLocalHomeomorph).chartedSpaceComap (H := K)
    IsPrincipalLieGroupoidAction J (J.prod I) I' (sliceBundleProj G σ) (sliceBundleMap σ) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  set hs := InducedCategory.isLocalHomeomorph_source_of_isLocalHomeomorph_smul (σ := σ)
    hΦ.isLocalHomeomorph
  let := hs.chartedSpaceComap (H := K)
  have hsub := (isLocalDiffeomorph_sliceBundleMap hΦ).isSubmersion (by simp)
  refine ⟨GroupoidAction.isPrincipal_inducedActionCategoryProd,
    surjective_sliceBundleMap_iff.2 hsurj, hsub, ?_⟩
  let := hsub.fiberPairsChartedSpace (by simp)
  have hemb := (hsub.isSmoothEmbedding_coe_fiberPairs (by simp)).contMDiff
  have hσ := contMDiff_of_contMDiff_smul_slice hΦ.contMDiff
  set e := InducedCategory.totalHomeomorphPullbackSMul (G := G) σ hσ.continuous
  -- A pair `((x, t), (y, s))` in one fibre of `π` gives the point `((t s⁻¹, y), x)` of the fibre
  -- product of the slice map with `σ`, the arrow from `x` to `y` labelled `s t⁻¹`.
  have hpb (z : {z : (X × G) × (X × G) // sliceBundleMap σ z.1 = sliceBundleMap σ z.2}) :
      (z.val.1.2 * z.val.2.2⁻¹) • σ z.val.2.1 = σ z.val.1.1 := by
    have hz := z.property
    rw [sliceBundleMap_apply, sliceBundleMap_apply] at hz
    rw [mul_smul, ← hz, smul_inv_smul]
  have hdiv (z : {z : (X × G) × (X × G) // sliceBundleMap σ z.1 = sliceBundleMap σ z.2}) :
      GroupoidAction.isPrincipal_inducedActionCategoryProd.div z.property =
        e.symm ⟨((z.val.1.2 * z.val.2.2⁻¹, z.val.2.1), z.val.1.1), hpb z⟩ := by
    refine e.eq_symm_apply.2 (Subtype.ext ?_)
    rw [InducedCategory.coe_totalHomeomorphPullbackSMul_apply,
      GroupoidAction.isPrincipal_inducedActionCategoryProd_div_hom,
      GroupoidAction.isPrincipal_inducedActionCategoryProd.div_right, sliceBundleProj_apply,
      GroupoidAction.isPrincipal_inducedActionCategoryProd.div_left, mul_inv_rev, inv_inv]
    rfl
  refine (hs.contMDiff_chartedSpaceComap_iff (I := J)).2 ⟨?_, ?_⟩
  · -- The division map is continuous, read through the fibre product.
    rw [funext hdiv]
    exact e.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  · -- The source of the division map from `(x, t)` is `x`.
    refine (contMDiff_fst.comp hemb.fst).congr fun z ↦ ?_
    exact GroupoidAction.isPrincipal_inducedActionCategoryProd.div_left z.property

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

open scoped ActionGroupoid in
/-- **The action groupoid acts smoothly on the principal bundle.** For a smooth action of a Lie
group `G` on `M` and a smooth `σ`, the action of the Lie groupoid `G ⋉ M`, with the product atlas
of labels and sources on its arrows, on `X × G` along `π (x, t) = t⁻¹ • σ x`, the arrow labelled
`g` sending `(x, t)` to `(x, t g⁻¹)`, is smooth. This is
`TauCeti.ActionGroupoid.isLieGroupoidAction` for the smooth equivariant map
`TauCeti.sliceBundleMapHom`. -/
theorem isLieGroupoidAction_actionCategory_sliceBundleMap [ContMDiffSMul I I' ∞ G M] [T2Space M]
    [SecondCountableTopology G] [SecondCountableTopology M] (hσ : ContMDiff J I' ∞ σ) :
    IsLieGroupoidAction I' (I.prod I') (J.prod I)
      fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q) :=
  letI := sliceBundleMulAction G X
  haveI := contMDiffSMul_sliceBundleMulAction (I := I) (J := J) (G := G) (X := X)
  ActionGroupoid.isLieGroupoidAction I I' (sliceBundleMapHom G σ) (contMDiff_sliceBundleMap hσ)

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [IsManifold I' ∞ M] in
open scoped ActionGroupoid in
/-- **The action groupoid acts principally on the principal bundle.** For a smooth action of a Lie
group `G` on `M`, the action of the Lie groupoid `G ⋉ M` on `X × G` along `π` is principal over
the projection `X × G → X`, a surjective submersion: the arrow carrying `(x, t)` to `(x, s)`,
labelled `s⁻¹ t` out of `π (x, t)`, depends smoothly on the pair. -/
theorem isPrincipalLieGroupoidAction_actionCategory_sliceBundleMap [ContMDiffSMul I I' ∞ G M]
    (hσ : ContMDiff J I' ∞ σ) :
    IsPrincipalLieGroupoidAction (I.prod I') (J.prod I) J
      (fun q : X × G ↦ ActionCategory.objEquiv G M (sliceBundleMap σ q)) (sliceBundleProj G σ) where
  isPrincipal := GroupoidAction.isPrincipal_actionCategory_sliceBundleMap
  surjective x := ⟨(x, 1), rfl⟩
  isSubmersion := isSubmersion_sliceBundleProj σ
  contMDiff_div := by
    have hfst := Manifold.isSubmersion_fst (I := J) (J := I) (n := ∞) (M := X) (N := G)
    let := hfst.fiberPairsChartedSpace (by simp)
    have hemb := (hfst.isSmoothEmbedding_coe_fiberPairs (by simp)).contMDiff
    refine ((ActionGroupoid.arrowDiffeomorph I I' ∞ G M).symm.contMDiff.comp
      ((((contMDiff_inv I ∞).comp (contMDiff_snd.comp hemb.snd)).mul
        (contMDiff_snd.comp hemb.fst)).prodMk
          ((contMDiff_sliceBundleMap hσ).comp hemb.fst))).congr
      fun z ↦ ?_
    rw [Function.comp_apply, ActionGroupoid.arrowDiffeomorph_symm_apply]
    exact GroupoidAction.isPrincipal_actionCategory_sliceBundleMap_div z.property

end Smooth

end TauCeti
