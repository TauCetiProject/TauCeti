/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Basic
public import TauCeti.Geometry.Manifold.Groupoid.Action
public import TauCeti.Geometry.Manifold.Instances.Comap.Basic
public import TauCeti.Topology.CategoryTheory.Cutoff
public import TauCeti.Topology.CategoryTheory.Elements.Basic

/-!
# The action groupoid of a smooth action of a proper étale groupoid

Let a groupoid `C` act on a map `p : X → C` (`TauCeti.GroupoidAction`). The **action groupoid**
`C ⋉ X` (`TauCeti.GroupoidAction.ActionGroupoid`) has the points of `X` as objects, and for every
arrow `a` of `C` and every `x` with `a.left = p x` an arrow `x ⟶ a · x`. It is the category of
elements of the functor `C ⥤ Type` of fibres of `p` (`TauCeti.GroupoidAction.toFunctor`), so its
arrows, their topology and their composition are those of `CategoryTheory.Functor.Elements`; this
file identifies its objects with `X` and gives it the structure of a Lie groupoid.

The objects carry the topology and the charts of `X`
(`TauCeti.GroupoidAction.ActionGroupoid.objDiffeomorph`). If the source of `C` is a local
homeomorphism, so is the source of `C ⋉ X`, which is its pullback along `p`, and the arrows carry
the charts pulled back along the source
(`TauCeti.GroupoidAction.ActionGroupoid.chartedSpaceArrows`). If `C` is a proper étale Lie groupoid
acting smoothly on a Hausdorff second-countable manifold `X`, then `C ⋉ X` is a proper étale Lie
groupoid (`TauCeti.GroupoidAction.ActionGroupoid.isProperEtaleGroupoid`): arrows of `C ⋉ X` with
source and target in compact sets lie over arrows of `C` with source and target in compact sets.
For a principal bundle `X` over the objects of an orbifold groupoid with an action of the arrows,
`C ⋉ X` is the orbifold groupoid presenting the total space.

The projection `C ⋉ X ⥤ C` is bijective on the arrows out of each object
(`CategoryTheory.Functor.Elements.bijective_star_π`). Hence a cutoff function of `C` pulls
back to a cutoff function of `C ⋉ X` (`TauCeti.GroupoidAction.ActionGroupoid.isCutoff_comp_obj`),
one that is constant on the fibres of `p`.

## Main definitions

* `TauCeti.GroupoidAction.ActionGroupoid`: the action groupoid `C ⋉ X`.
* `TauCeti.GroupoidAction.ActionGroupoid.objEquiv`, `objHomeomorph`, `objDiffeomorph`: the
  identification of `X` with the objects.
* `TauCeti.GroupoidAction.ActionGroupoid.arrow`: the arrow `x ⟶ a · x` given by an arrow `a`.
* `TauCeti.GroupoidAction.ActionGroupoid.map`: the functor induced by an equivariant map.
* `TauCeti.GroupoidAction.ActionGroupoid.chartedSpaceArrows`: the charts of the arrows, pulled back
  along the source.

## Main results

* `TauCeti.GroupoidAction.ActionGroupoid.bijective_star_map`: the functors induced by equivariant
  maps are bijective on the arrows out of each object.
* `TauCeti.GroupoidAction.ActionGroupoid.isCutoff_comp_obj`: cutoff functions pull back along the
  anchor.
* `TauCeti.GroupoidAction.ActionGroupoid.contMDiff_arrow`: smooth families of arrows of `C` and of
  points over their sources give smooth families of arrows of `C ⋉ X`.
* `TauCeti.GroupoidAction.ActionGroupoid.isProperEtaleGroupoid`: the action groupoid of a smooth
  action of a proper étale Lie groupoid is a proper étale Lie groupoid.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.3 (action groupoids of
  groupoid actions).
* I. Moerdijk, [*Orbifolds as groupoids: an introduction*](https://arxiv.org/abs/math/0203100),
  Sections 1 and 2 (proper étale groupoids and their actions).
-/

public section

noncomputable section

open CategoryTheory Function Set Topology
open scoped Manifold ContDiff

namespace TauCeti

/-! ### Objects and arrows -/

/-- The **action groupoid** `C ⋉ X` of an action of `C` on a map `p : X → C`, as the category of
elements of the functor of fibres of `p`. Its objects are the points of `X`
(`TauCeti.GroupoidAction.ActionGroupoid.objEquiv`), and an arrow `a` of `C` with source `p x` gives
an arrow `x ⟶ a · x` (`TauCeti.GroupoidAction.ActionGroupoid.arrow`). It is a category for every
category `C`, and a groupoid when `C` is one. -/
abbrev GroupoidAction.ActionGroupoid (C : Type*) [Category C] {X : Type*} (p : X → C)
    [GroupoidAction C p] :=
  (toFunctor C p).Elements

namespace GroupoidAction.ActionGroupoid

section Algebra

variable (C : Type*) [Category C] {X : Type*} (p : X → C) [GroupoidAction C p]

/-- The points of `X` are the objects of the action groupoid: the point `x` is the object over
`p x` given by `x` as a point of the fibre. -/
def objEquiv : X ≃ ActionGroupoid C p where
  toFun x := ⟨(⟨x, rfl⟩ : {y : X // p y = p x})⟩
  invFun z := z.val.val
  left_inv _ := rfl
  right_inv z := by
    obtain ⟨x, rfl⟩ := z
    rfl

variable {C p}

/-- The object of `C` underlying the object `x` is the anchor `p x`. -/
@[simp]
theorem obj_objEquiv (x : X) : (objEquiv C p x).obj = p x := (rfl)

/-- The point of the fibre underlying the object `x` is `x`. -/
theorem coe_val_objEquiv (x : X) :
    ((show {y : X // p y = (objEquiv C p x).obj} from (objEquiv C p x).val) : X) = x := (rfl)

/-- The point of `X` underlying an object lies over the underlying object of `C`. -/
theorem anchor_objEquiv_symm (z : ActionGroupoid C p) : p ((objEquiv C p).symm z) = z.obj :=
  z.val.property

/-- The action groupoid of an action of a groupoid is a groupoid. -/
instance [IsGroupoid C] : IsGroupoid (ActionGroupoid C p) :=
  letI := Groupoid.ofIsGroupoid (C := C)
  inferInstance

/-- The target of an arrow is the translate of its source. -/
theorem right_eq_objEquiv_act (a : Quiver.Total (ActionGroupoid C p)) :
    a.right = objEquiv C p (GroupoidAction.act ⟨a.left.obj, a.right.obj, a.hom.hom⟩
      ((objEquiv C p).symm a.left) (anchor_objEquiv_symm _).symm) := by
  rw [← Equiv.symm_apply_eq]
  exact ((GroupoidAction.coe_fiberMap _ _).symm.trans (congrArg Subtype.val a.hom.map_val)).symm

/-- The arrow of the action groupoid from `x` to `a · x` given by an arrow `a` of `C` with source
`p x`. -/
@[expose]
def arrow (a : Quiver.Total C) (x : X) (h : a.left = p x) : Quiver.Total (ActionGroupoid C p) where
  left := objEquiv C p x
  right := objEquiv C p (act a x h)
  hom := Functor.Elements.homMk (Quiver.homOfEq a.hom (h.trans (obj_objEquiv x).symm)
      ((p_act a x h).symm.trans (obj_objEquiv _).symm)) <|
    Subtype.ext ((coe_fiberMap _ _).trans ((act_congr
      (Quiver.Total.mk_homOfEq a _ _) (coe_val_objEquiv x) _ h).trans (coe_val_objEquiv _).symm))

/-- The arrow of `C` underlying `arrow a x` is `a`. -/
@[simp]
theorem mk_arrow_hom_hom (a : Quiver.Total C) (x : X) (h : a.left = p x) :
    (⟨(arrow a x h).left.obj, (arrow a x h).right.obj, (arrow a x h).hom.hom⟩ : Quiver.Total C) =
      a :=
  Quiver.Total.mk_homOfEq a _ _

/-- The arrows out of `x` are the arrows of `C` out of `p x`. -/
theorem bijective_arrow (x : X) :
    Bijective fun f : Σ n, (p x ⟶ n) ↦
      (⟨(arrow ⟨p x, f.1, f.2⟩ x rfl).right, (arrow ⟨p x, f.1, f.2⟩ x rfl).hom⟩ :
        Σ z, (objEquiv C p x ⟶ z)) := by
  refine (Bijective.of_comp_iff'
    (Functor.Elements.bijective_star_π (toFunctor C p) (objEquiv C p x)) _).1 ?_
  -- The composite with the projection is the identity.
  have h (f : Σ n, (p x ⟶ n)) := Quiver.Total.mk_sigma_injective (p x)
    (a₁ := ⟨_, (arrow ⟨p x, f.1, f.2⟩ x rfl).hom.hom⟩) (a₂ := f)
    (mk_arrow_hom_hom ⟨p x, f.1, f.2⟩ x rfl)
  exact bijective_iff_has_inverse.2 ⟨id, h, h⟩

section Map

variable {Y : Type*} {q : Y → C} [GroupoidAction C q] {φ : X → Y}

/-- The functor of action groupoids induced by an equivariant map `φ : X → Y`. It sends the object
`x` to `φ x` and lies over the identity of `C`. -/
def map (hφ : GroupoidAction.IsEquivariant p q φ) : ActionGroupoid C p ⥤ ActionGroupoid C q where
  obj z := ⟨hφ.fiberRestrict z.obj z.val⟩
  map {z w} f := Functor.Elements.homMk f.hom <| by
    rw [← show (toFunctor C p).map f.hom z.val = w.val from f.map_val]
    exact (hφ.fiberRestrict_fiberMap f.hom z.val).symm

/-- The functor induced by `φ` sends the object `x` to the object `φ x`. -/
theorem map_obj (hφ : GroupoidAction.IsEquivariant p q φ) (z : ActionGroupoid C p) :
    (map hφ).obj z = objEquiv C q (φ ((objEquiv C p).symm z)) := by
  rw [← Equiv.symm_apply_eq]
  exact hφ.coe_fiberRestrict z.obj z.val

/-- The functor induced by an equivariant map lies over `C`. -/
@[simp]
theorem obj_map_obj (hφ : GroupoidAction.IsEquivariant p q φ) (z : ActionGroupoid C p) :
    ((map hφ).obj z).obj = z.obj := (rfl)

/-- The functor induced by an equivariant map is bijective on the arrows out of each object, as
both action groupoids have the arrows of `C` there. -/
theorem bijective_star_map (hφ : GroupoidAction.IsEquivariant p q φ) (z : ActionGroupoid C p) :
    Bijective ((map hφ).toPrefunctor.star z) :=
  (Bijective.of_comp_iff' (Functor.Elements.bijective_star_π (toFunctor C q) ((map hφ).obj z)) _).1
    (Functor.Elements.bijective_star_π (toFunctor C p) z)

end Map

end Algebra

section Topology

variable {C : Type*} [Category C] {X : Type*} [TopologicalSpace X] {p : X → C}
  [GroupoidAction C p]

/-- The objects carry the topology of `X`. -/
instance instTopologicalSpaceObjects : TopologicalSpace (ActionGroupoid C p) :=
  .induced (objEquiv C p).symm inferInstance

variable (C p) in
/-- The identification of `X` with the objects of the action groupoid, as a homeomorphism. -/
def objHomeomorph : X ≃ₜ ActionGroupoid C p :=
  ((objEquiv C p).symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm

/-- The homeomorphism of `X` with the objects is `objEquiv`. -/
@[simp]
theorem coe_objHomeomorph : ⇑(objHomeomorph C p) = objEquiv C p := (rfl)

/-- The inverse of the homeomorphism of `X` with the objects is the inverse of `objEquiv`. -/
@[simp]
theorem coe_objHomeomorph_symm : ⇑(objHomeomorph C p).symm = (objEquiv C p).symm := (rfl)

/-- The objects are Hausdorff when `X` is. -/
instance [T2Space X] : T2Space (ActionGroupoid C p) :=
  (objHomeomorph C p).symm.isEmbedding.t2Space

/-- The objects are second-countable when `X` is. -/
instance [SecondCountableTopology X] : SecondCountableTopology (ActionGroupoid C p) :=
  (objHomeomorph C p).symm.isEmbedding.isInducing.secondCountableTopology

/-- The object of `C` under an object of the action groupoid depends continuously on it, when the
anchor is continuous. -/
theorem continuous_obj [TopologicalSpace C] (hp : Continuous p) :
    Continuous (Functor.Elements.obj : ActionGroupoid C p → C) :=
  (hp.comp (objHomeomorph C p).symm.continuous).congr anchor_objEquiv_symm

variable [TopologicalSpace (Quiver.Total C)]

/-- The target map of the action groupoid of a continuous action is continuous. -/
theorem continuous_target
    (ha : Continuous fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦
      GroupoidAction.act q.val.1 q.val.2 q.property) :
    Continuous (Quiver.Total.right : Quiver.Total (ActionGroupoid C p) → ActionGroupoid C p) := by
  have h : Continuous fun a : Quiver.Total (ActionGroupoid C p) ↦
      (⟨(⟨a.left.obj, a.right.obj, a.hom.hom⟩, (objEquiv C p).symm a.left),
        (anchor_objEquiv_symm _).symm⟩ : {q : Quiver.Total C × X // q.1.left = p q.2}) :=
    (Functor.Elements.continuous_total_π.prodMk ((objHomeomorph C p).symm.continuous.comp
      Functor.Elements.continuous_source)).subtype_mk _
  exact ((objHomeomorph C p).continuous.comp (ha.comp h)).congr fun a ↦
    (right_eq_objEquiv_act a).symm

/-- **Cutoff functions pull back along the anchor.** If `c` is a cutoff function of `C`, then
`c ∘ p` is a cutoff function of the action groupoid of a continuous action. The arrows out of `x`
are those of `C` out of `p x`, so the sums agree, and the arrows with source in a compact set `K`
and target in the support lie over `K` and a compact set of arrows of `C`. -/
theorem isCutoff_comp_obj [TopologicalSpace C] [T2Space C] {c : C → ℝ} (hc : Quiver.IsCutoff c)
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C)) (hp : Continuous p)
    (ha : Continuous fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦
      GroupoidAction.act q.val.1 q.val.2 q.property) :
    Quiver.IsCutoff fun z : ActionGroupoid C p ↦ c z.obj where
  nonneg z := hc.nonneg _
  finsum_eq_one z :=
    (Quiver.Total.finsum_mem_preimage_left_singleton
      (fun a : Quiver.Total (ActionGroupoid C p) ↦ c a.right.obj) z).trans
      ((finsum_comp_equiv
        (Equiv.ofBijective _ (Functor.Elements.bijective_star_π (toFunctor C p) z))
        (f := fun q : Σ n, (z.obj ⟶ n) ↦ c q.1)).trans (hc.finsum_sigma_eq_one z.obj))
  isCompact_preimage_inter K hK := by
    have hobj := continuous_obj (C := C) hp
    -- The arrows are the pairs `(a, z)` with `a.left = z.obj`, a closed condition.
    have hemb : IsClosedEmbedding fun a : Quiver.Total (ActionGroupoid C p) ↦
        ((⟨a.left.obj, a.right.obj, a.hom.hom⟩ : Quiver.Total C), a.left) := by
      refine ⟨Functor.Elements.isEmbedding_total, ?_⟩
      have hrange : range (fun a : Quiver.Total (ActionGroupoid C p) ↦
          ((⟨a.left.obj, a.right.obj, a.hom.hom⟩ : Quiver.Total C), a.left)) =
          {q | q.1.left = q.2.obj} := by
        refine Set.ext fun q ↦ ⟨?_, fun h ↦ ⟨(Functor.Elements.totalEquiv _).symm ⟨q, h⟩, ?_⟩⟩
        · rintro ⟨a, rfl⟩
          rfl
        · simpa only [Functor.Elements.totalEquiv_apply] using
            congrArg Subtype.val ((Functor.Elements.totalEquiv _).apply_symm_apply ⟨q, h⟩)
      exact hrange ▸ isClosed_eq (hs.comp continuous_fst) (hobj.comp continuous_snd)
    have hcpt := hemb.isCompact_preimage ((hc.isCompact_preimage_inter (hK.image hobj)).prod hK)
    convert hcpt.inter_right ((isClosed_tsupport (fun z : ActionGroupoid C p ↦ c z.obj)).preimage
      (continuous_target ha)) using 1
    exact Set.ext fun a ↦ ⟨fun h ↦ ⟨⟨⟨mem_image_of_mem _ h.1,
      tsupport_comp_subset_preimage c hobj h.2⟩, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩

/-- The action groupoid of a continuous action of a topological groupoid is a topological
groupoid. -/
theorem isTopologicalGroupoid [TopologicalSpace C] [IsGroupoid C] [IsTopologicalGroupoid C]
    (hp : Continuous p)
    (ha : Continuous fun q : {q : Quiver.Total C × X // q.1.left = p q.2} ↦
      GroupoidAction.act q.val.1 q.val.2 q.property) :
    IsTopologicalGroupoid (ActionGroupoid C p) where
  continuous_source := Functor.Elements.continuous_source
  continuous_target := continuous_target ha
  continuous_unit := Functor.Elements.continuous_unit IsTopologicalGroupoid.continuous_unit
    (continuous_obj hp)
  continuous_inverse := by
    let := Groupoid.ofIsGroupoid (C := C)
    exact Functor.Elements.continuous_inverse (G := C) IsTopologicalGroupoid.continuous_inverse
      (continuous_target ha)
  continuous_comp := by
    simpa only [Quiver.Total.comp_def] using
      Functor.Elements.continuous_comp (F := GroupoidAction.toFunctor C p)
        (by simpa only [Quiver.Total.comp_def] using IsTopologicalGroupoid.continuous_comp (C := C))

end Topology

section Manifold

variable {E H E' H' EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX}
  {C : Type*} [Category C]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] {p : X → C} [GroupoidAction C p]

/-- The objects carry the charts of `X`. -/
instance instChartedSpaceObjects : ChartedSpace HX (ActionGroupoid C p) :=
  (objHomeomorph C p).symm.pullbackChartedSpace

/-- The objects form a smooth manifold when `X` is one. -/
instance instIsManifoldObjects [IsManifold K ∞ X] : IsManifold K ∞ (ActionGroupoid C p) :=
  (objHomeomorph C p).symm.pullback_isManifold K ∞

/-- The identification of the points of `X` with the objects is smooth. -/
theorem contMDiff_objEquiv : ContMDiff K K ∞ (objEquiv C p) :=
  ((objHomeomorph C p).symm.pullbackDiffeomorph K ∞).symm.contMDiff.congr fun x ↦
    (congrFun ((objHomeomorph C p).symm.coe_pullbackDiffeomorph_symm K ∞) x).symm

/-- The identification of the objects with the points of `X` is smooth. -/
theorem contMDiff_objEquiv_symm : ContMDiff K K ∞ (objEquiv C p).symm :=
  ((objHomeomorph C p).symm.pullbackDiffeomorph K ∞).contMDiff.congr fun z ↦
    (congrFun ((objHomeomorph C p).symm.coe_pullbackDiffeomorph K ∞) z).symm

variable (K C p) in
/-- The identification of `X` with the objects of the action groupoid, as a diffeomorphism. -/
@[expose]
def objDiffeomorph : X ≃ₘ^∞⟮K, K⟯ ActionGroupoid C p where
  toEquiv := objEquiv C p
  contMDiff_toFun := contMDiff_objEquiv
  contMDiff_invFun := contMDiff_objEquiv_symm

/-- The diffeomorphism of `X` with the objects is `objEquiv`. -/
@[simp]
theorem coe_objDiffeomorph : ⇑(objDiffeomorph K C p) = objEquiv C p := rfl

/-- The inverse of the diffeomorphism of `X` with the objects is the inverse of `objEquiv`. -/
@[simp]
theorem coe_objDiffeomorph_symm :
    ⇑(objDiffeomorph K C p).symm = (objEquiv C p).symm := rfl

section Map

variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {L : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
  {q : Y → C} [GroupoidAction C q] {φ : X → Y}

/-- The functor induced by a smooth equivariant map is smooth on objects. -/
theorem contMDiff_map_obj (hφ : GroupoidAction.IsEquivariant p q φ) (hφs : ContMDiff K L ∞ φ) :
    ContMDiff K L ∞ (map hφ).obj := by
  have h := (objDiffeomorph L C q).contMDiff.comp
    (hφs.comp (objDiffeomorph K C p).symm.contMDiff)
  rw [coe_objDiffeomorph, coe_objDiffeomorph_symm] at h
  exact h.congr (map_obj hφ)

end Map

variable [TopologicalSpace C] [TopologicalSpace (Quiver.Total C)]
  (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) (hp : Continuous p)

/-- The charts of the arrows of the action groupoid, pulled back along the source, which is a local
homeomorphism because that of `C` is. This is not an instance, as it depends on `hs` and `hp`. -/
@[instance_reducible]
def chartedSpaceArrows : ChartedSpace HX (Quiver.Total (ActionGroupoid C p)) :=
  (Functor.Elements.isLocalHomeomorph_source hs (continuous_obj hp)).chartedSpaceComap

/-- The arrows of the action groupoid form a smooth manifold. -/
theorem isManifold_arrows [IsManifold K ∞ X] :
    letI := chartedSpaceArrows (HX := HX) hs hp
    IsManifold K ∞ (Quiver.Total (ActionGroupoid C p)) :=
  (Functor.Elements.isLocalHomeomorph_source hs (continuous_obj hp)).isManifold_chartedSpaceComap

/-- The source of the action groupoid is a local diffeomorphism. -/
theorem isLocalDiffeomorph_source :
    letI := chartedSpaceArrows (HX := HX) hs hp
    IsLocalDiffeomorph K K ∞
      (Quiver.Total.left : Quiver.Total (ActionGroupoid C p) → ActionGroupoid C p) :=
  (Functor.Elements.isLocalHomeomorph_source hs
    (continuous_obj hp)).isLocalDiffeomorph_chartedSpaceComap

/-- **Smooth families of arrows.** If the points `x y` depend smoothly on `y` and the arrows `a y`
of `C` with source `p (x y)` continuously, then the arrows `x y ⟶ a y · x y` of the action groupoid
depend smoothly on `y`. Continuity of `a` suffices because the source is a local diffeomorphism. -/
theorem contMDiff_arrow {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {L : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N]
    {a : N → Quiver.Total C} {x : N → X} (ha : Continuous a) (hx : ContMDiff L K ∞ x)
    (h : ∀ y, (a y).left = p (x y)) :
    letI := chartedSpaceArrows (HX := HX) hs hp
    ContMDiff L K ∞ fun y ↦ arrow (a y) (x y) (h y) := by
  let := chartedSpaceArrows (HX := HX) hs hp
  have hx' := (objDiffeomorph K C p).contMDiff.comp hx
  rw [coe_objDiffeomorph] at hx'
  refine ((isLocalDiffeomorph_source (K := K) hs hp).comp_contMDiff_iff ?_).1 hx'
  refine Functor.Elements.isEmbedding_total.continuous_iff.2
    ((ha.prodMk hx'.continuous).congr fun y ↦ ?_)
  exact Prod.ext (mk_arrow_hom_hom (a y) (x y) (h y)).symm rfl

section Map

variable {Y EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {L : ModelWithCorners ℝ EY HY} [TopologicalSpace Y] [ChartedSpace HY Y]
  {q : Y → C} [GroupoidAction C q] {φ : X → Y}

include hs hp in
/-- The functor induced by a smooth equivariant map is smooth on arrows. -/
theorem contMDiff_map_mapTotal (hφ : GroupoidAction.IsEquivariant p q φ)
    (hφs : ContMDiff K L ∞ φ) (hq : Continuous q) :
    letI := chartedSpaceArrows (HX := HX) hs hp
    letI := chartedSpaceArrows (HX := HY) hs hq
    ContMDiff K L ∞ (map hφ).toPrefunctor.mapTotal := by
  let := chartedSpaceArrows (HX := HX) hs hp
  let := chartedSpaceArrows (HX := HY) hs hq
  have hl := (contMDiff_map_obj hφ hφs).comp (isLocalDiffeomorph_source (K := K) hs hp).contMDiff
  refine ((isLocalDiffeomorph_source (K := L) hs hq).comp_contMDiff_iff ?_).1 hl
  exact Functor.Elements.isEmbedding_total.continuous_iff.2
    (Functor.Elements.continuous_total_π.prodMk hl.continuous)

end Map

variable [ChartedSpace H C] [ChartedSpace H' (Quiver.Total C)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ E'] [J.Boundaryless] hs in
/-- The projection of the action groupoid to `C` is smooth on arrows, when the source of `C` is a
local diffeomorphism and the anchor is smooth. -/
theorem contMDiff_total_π
    (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
    (hp : ContMDiff K I ∞ p) :
    letI := chartedSpaceArrows (HX := HX) hs.isLocalHomeomorph hp.continuous
    ContMDiff K J ∞ fun a : Quiver.Total (ActionGroupoid C p) ↦
      (⟨a.left.obj, a.right.obj, a.hom.hom⟩ : Quiver.Total C) := by
  let := chartedSpaceArrows (HX := HX) hs.isLocalHomeomorph hp.continuous
  refine (hs.comp_contMDiff_iff Functor.Elements.continuous_total_π).1 ?_
  exact ((hp.comp (objDiffeomorph K C p).symm.contMDiff).comp (isLocalDiffeomorph_source (K := K)
    hs.isLocalHomeomorph hp.continuous).contMDiff).congr fun a ↦ by simp [anchor_objEquiv_symm]

variable [IsGroupoid C] [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)] [IsManifold K ∞ X]
  [FiniteDimensional ℝ EX] [K.Boundaryless]

include I J in
/-- The target map of the action groupoid of a smooth action is smooth. -/
theorem contMDiff_target [IsLieGroupoid I J C] [IsLieGroupoidAction I J K p]
    (hs : IsLocalDiffeomorph J I ∞ (Quiver.Total.left : Quiver.Total C → C))
    (hp : ContMDiff K I ∞ p) :
    letI := chartedSpaceArrows (HX := HX) hs.isLocalHomeomorph hp.continuous
    ContMDiff K K ∞
      (Quiver.Total.right : Quiver.Total (ActionGroupoid C p) → ActionGroupoid C p) := by
  let := chartedSpaceArrows (HX := HX) hs.isLocalHomeomorph hp.continuous
  have hl := (isLocalDiffeomorph_source (K := K) hs.isLocalHomeomorph hp.continuous).contMDiff
  have hx := (objDiffeomorph K C p).symm.contMDiff.comp hl
  rw [coe_objDiffeomorph_symm] at hx
  have h := (objDiffeomorph K C p).contMDiff.comp
    ((contMDiff_total_π hs hp).groupoidAct I J le_rfl hx fun a ↦ (anchor_objEquiv_symm _).symm)
  rw [coe_objDiffeomorph] at h
  exact h.congr right_eq_objEquiv_act

/-- **The action groupoid of a proper étale Lie groupoid is proper étale.** If a proper étale Lie
groupoid `C` acts smoothly on a Hausdorff second-countable manifold `X`, then `C ⋉ X`, with the
charts of its arrows pulled back along the source, is a proper étale Lie groupoid. -/
theorem isProperEtaleGroupoid [IsProperEtaleGroupoid I J C] [IsLieGroupoidAction I J K p]
    [T2Space X] [SecondCountableTopology X]
    (hs : IsLocalHomeomorph (Quiver.Total.left : Quiver.Total C → C)) (hp : Continuous p) :
    letI := chartedSpaceArrows (HX := HX) hs hp
    haveI := isManifold_arrows (K := K) hs hp
    IsProperEtaleGroupoid K K (ActionGroupoid C p) := by
  let := chartedSpaceArrows (HX := HX) hs hp
  have := isManifold_arrows (K := K) hs hp
  have hs' := IsProperEtaleGroupoid.isLocalDiffeomorph_source (I := I) (J := J) (C := C)
  have hp' := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  have hl := isLocalDiffeomorph_source (K := K) hs hp
  have hr := contMDiff_target (I := I) (J := J) hs' hp'
  have := IsLieGroupoid.isTopologicalGroupoid I J C
  have := IsProperEtaleGroupoid.t2Space_arrows (I := I) (J := J) (C := C)
  have : SecondCountableTopology (Quiver.Total C) :=
    IsLieGroupoid.secondCountableTopology_arrows (I := I) (J := J) (C := C)
  let := IsLieGroupoid.actionDomainChartedSpace I J hp'
  have := isTopologicalGroupoid hp
    (IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := p)).continuous
  refine .of_isTopologicalGroupoid hl (fun a ↦ ?_) (Functor.Elements.isProperMap_source_target
    (IsProperEtaleGroupoid.isProperMap_source_target (I := I) (J := J)) (continuous_obj hp)
      hr.continuous)
  -- Inversion is a smooth involution exchanging source and target.
  have hinv : ContMDiff K K ∞ fun a : Quiver.Total (ActionGroupoid C p) ↦
      (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total (ActionGroupoid C p)) :=
    (hl.comp_contMDiff_iff IsTopologicalGroupoid.continuous_inverse).1 hr
  let ι : Quiver.Total (ActionGroupoid C p) ≃ₘ^∞⟮K, K⟯ Quiver.Total (ActionGroupoid C p) :=
    { toFun a := ⟨a.right, a.left, inv a.hom⟩
      invFun a := ⟨a.right, a.left, inv a.hom⟩
      left_inv a := by simp
      right_inv a := by simp
      contMDiff_toFun := hinv
      contMDiff_invFun := hinv }
  exact IsLocalDiffeomorphAt.comp (hf := ι.isLocalDiffeomorph a) (hg := hl (ι a))

end Manifold

end GroupoidAction.ActionGroupoid

end TauCeti
