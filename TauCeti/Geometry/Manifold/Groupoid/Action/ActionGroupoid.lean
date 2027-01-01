/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Etale.Proper.Basic
public import TauCeti.Geometry.Manifold.Groupoid.Action
public import TauCeti.Geometry.Manifold.Instances.Comap.Basic
public import TauCeti.Topology.CategoryTheory.Elements.Action

/-!
# The action groupoid of a smooth action of a proper étale groupoid

Let a groupoid `C` act on a map `p : X → C` (`TauCeti.GroupoidAction`), and let
`C ⋉ X` be its action groupoid (`TauCeti.GroupoidAction.ActionGroupoid`), the category of elements
of the functor of fibres of `p`. This file gives it the structure of a Lie groupoid.

The objects carry the charts of `X`
(`TauCeti.GroupoidAction.ActionGroupoid.objDiffeomorph`). If the source of `C` is a local
homeomorphism, so is the source of `C ⋉ X`, which is its pullback along `p`, and the arrows carry
the charts pulled back along the source
(`TauCeti.GroupoidAction.ActionGroupoid.chartedSpaceArrows`). If `C` is a proper étale Lie groupoid
acting smoothly on a Hausdorff second-countable manifold `X`, then `C ⋉ X` is a proper étale Lie
groupoid (`TauCeti.GroupoidAction.ActionGroupoid.isProperEtaleGroupoid`): arrows of `C ⋉ X` with
source and target in compact sets lie over arrows of `C` with source and target in compact sets.
The anchor of a smooth action pulls smooth functions and cutoff functions on `C` back to `C ⋉ X`
(`TauCeti.GroupoidAction.ActionGroupoid.contMDiff_obj`,
`TauCeti.IsLieGroupoidAction.isCutoff_comp_obj`).
For a principal bundle `X` over the objects of an orbifold groupoid with an action of the arrows,
`C ⋉ X` is the orbifold groupoid presenting the total space.

## Main definitions

* `TauCeti.GroupoidAction.ActionGroupoid.objDiffeomorph`: the identification of `X` with the
  objects, as a diffeomorphism.
* `TauCeti.GroupoidAction.ActionGroupoid.chartedSpaceArrows`: the charts of the arrows, pulled back
  along the source.

## Main results

* `TauCeti.GroupoidAction.ActionGroupoid.contMDiff_obj`: the projection of the objects of `C ⋉ X`
  to those of `C` is smooth when the anchor is.
* `TauCeti.GroupoidAction.ActionGroupoid.contMDiff_arrow`: smooth families of arrows of `C` and of
  points over their sources give smooth families of arrows of `C ⋉ X`.
* `TauCeti.IsLieGroupoidAction.isCutoff_comp_obj`: cutoff functions of `C` pull back to `C ⋉ X`.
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

namespace TauCeti.GroupoidAction.ActionGroupoid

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

variable (K C p) in
/-- The identification of `X` with the objects of the action groupoid, as a diffeomorphism: the
inverse of the identification of the objects with `X`, a diffeomorphism for the charts pulled back
along it (`Homeomorph.pullbackDiffeomorph`). -/
def objDiffeomorph : X ≃ₘ^∞⟮K, K⟯ ActionGroupoid C p :=
  ((objHomeomorph C p).symm.pullbackDiffeomorph K ∞).symm

/-- The diffeomorphism of `X` with the objects is `objEquiv`. -/
@[simp]
theorem coe_objDiffeomorph : ⇑(objDiffeomorph K C p) = objEquiv C p := by
  rw [objDiffeomorph, Homeomorph.coe_pullbackDiffeomorph_symm, Homeomorph.symm_symm,
    coe_objHomeomorph]

/-- The inverse of the diffeomorphism of `X` with the objects is the inverse of `objEquiv`. -/
@[simp]
theorem coe_objDiffeomorph_symm :
    ⇑(objDiffeomorph K C p).symm = (objEquiv C p).symm := by
  rw [← coe_objHomeomorph_symm]
  exact Homeomorph.coe_pullbackDiffeomorph (I := K) (n := ∞) _

/-- The identification of the points of `X` with the objects is smooth. -/
theorem contMDiff_objEquiv : ContMDiff K K ∞ (objEquiv C p) := by
  simpa using (objDiffeomorph K C p).contMDiff

/-- The identification of the objects with the points of `X` is smooth. -/
theorem contMDiff_objEquiv_symm : ContMDiff K K ∞ (objEquiv C p).symm := by
  simpa using (objDiffeomorph K C p).symm.contMDiff

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The object of `C` under an object of the action groupoid depends smoothly on it, when the
anchor is smooth. -/
theorem contMDiff_obj [TopologicalSpace C] [ChartedSpace H C] (hp : ContMDiff K I ∞ p) :
    ContMDiff K I ∞ (Functor.Elements.obj : ActionGroupoid C p → C) :=
  (hp.comp contMDiff_objEquiv_symm).congr fun z ↦ (anchor_objEquiv_symm z).symm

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
  refine ((isLocalDiffeomorph_source (K := K) hs hp).comp_contMDiff_iff ?_).1
    (hx'.congr fun y ↦ arrow_left (a y) (x y) (h y))
  refine Functor.Elements.isEmbedding_total.continuous_iff.2
    ((ha.prodMk hx'.continuous).congr fun y ↦ ?_)
  exact Prod.ext (mk_arrow_hom_hom (a y) (x y) (h y)).symm (arrow_left (a y) (x y) (h y)).symm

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
  -- On arrows, the functor lies over `C` (`map_π`) and on sources it is `(map hφ).obj`.
  refine Functor.Elements.isEmbedding_total.continuous_iff.2
    ((Functor.Elements.continuous_total_π.prodMk hl.continuous).congr fun a ↦ ?_)
  exact Prod.ext
    (congrArg (fun F : ActionGroupoid C p ⥤ C ↦ F.toPrefunctor.mapTotal a) (map_π hφ)).symm rfl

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
  exact (contMDiff_obj hp).comp
    (isLocalDiffeomorph_source (K := K) hs.isLocalHomeomorph hp.continuous).contMDiff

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

include I J K in
/-- A cutoff function of a Lie groupoid `C` pulls back to one of the action groupoid of a smooth
action. This is `TauCeti.GroupoidAction.ActionGroupoid.isCutoff_comp_obj`, whose continuity
hypotheses a smooth action satisfies. -/
theorem _root_.TauCeti.IsLieGroupoidAction.isCutoff_comp_obj [IsLieGroupoid I J C]
    [IsLieGroupoidAction I J K p] {c : C → ℝ} (hc : Quiver.IsCutoff c) :
    Quiver.IsCutoff fun z : ActionGroupoid C p ↦ c z.obj := by
  have := IsLieGroupoid.t2Space_objects (I := I) (J := J) (C := C)
  have hp := IsLieGroupoidAction.contMDiff_anchor (I := I) (J := J) (K := K) (p := p)
  let := IsLieGroupoid.actionDomainChartedSpace I J hp
  exact ActionGroupoid.isCutoff_comp_obj hc (IsLieGroupoid.contMDiff_source I J C).continuous
    hp.continuous (IsLieGroupoidAction.contMDiff_act (I := I) (J := J) (K := K) (p := p)).continuous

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
  -- The target is a local diffeomorphism because it is smooth for the charts pulled back along
  -- the source.
  exact .of_isTopologicalGroupoid hl
    (IsTopologicalGroupoid.isLocalDiffeomorph_target_of_contMDiff_target
      (Functor.Elements.isLocalHomeomorph_source hs (continuous_obj hp)) hr)
    (Functor.Elements.isProperMap_source_target
      (IsProperEtaleGroupoid.isProperMap_source_target (I := I) (J := J)) (continuous_obj hp)
      hr.continuous)

end TauCeti.GroupoidAction.ActionGroupoid
