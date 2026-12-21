/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import TauCeti.AlgebraicTopology.Homotopy.CWApproximation.Delayed
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence

/-!
# Relative CW approximation

Let `f : Z ⟶ X` be a map out of a Hausdorff space `Z`, and `z` a point of `Z`. Attaching cells to
`Z` dimension by dimension extends `f` to a weak homotopy equivalence when `X` is path-connected
(Hatcher, Proposition 4.13 and Example 4.14, where the cells are attached to a CW approximation of
a subspace). This file builds the resulting space `TauCeti.relCWApproximation f z`, a relative CW
complex over `Z` (`TauCeti.relCWApproximationRelativeCWComplex`), with the inclusion
`TauCeti.relCWApproximationIncl f z` of `Z` and the extension `TauCeti.relCWApproximationMap f z`
of `f`. The tower of stages is:

* stage `0` is `Z` itself, and no `0`-cells are attached;
* stage `1` attaches an arc from `z` to `w` for every point `w` of `Z` and every path from `f z` to
  `f w`, sent along that path. The arcs from `z` to itself are circles, one for every loop of `X`
  at `f z`, so that the map is surjective on `π₁`; the other arcs join `z` to the points of `Z`
  whose images are joined to `f z`, so that `Z` need not be path-connected;
* stage `n + 1`, for `n ≥ 1`, is the inductive step `TauCeti.cwApproximationStep` applied to stage
  `n`: it attaches `(n + 1)`-cells killing the kernel of the map on `πₙ`, and `(n + 1)`-spheres sent
  onto representatives of every class of `πₙ₊₁(X, f z)`.

Thus `TopCat.Hom.cwApproximationArcMap` gives the initial map for
`TopCat.Hom.delayedCWStage` starting in degree one.

Let `k ≥ 1`. The stage carrying the cells of dimension at most `k + 1` maps onto `πₖ` of the
colimit (Hatcher, Corollary 4.12), and its map to `X` is bijective on `πₖ` by the inductive step.
So the extension of `f` is bijective on `πₖ` at the image of `z`
(`TauCeti.bijective_homotopyGroupMap_relCWApproximationMap`). No `0`-cells are attached, so every
point of the colimit is joined to a point of `Z`
(`TauCeti.exists_joined_relCWApproximationIncl`), and that point is joined to `z` along its arc
when its image is joined to `f z` (`TauCeti.joined_relCWApproximationIncl`). So the colimit is
path-connected as soon as the image of `f` lies in the path component of `f z`
(`TauCeti.pathConnectedSpace_relCWApproximation`), and the extension is a weak homotopy equivalence
as soon as `X` is path-connected (`TauCeti.isWeakHomotopyEquivalence_relCWApproximationMap`).

The CW approximation of a path-connected space (`TauCeti.cwApproximation`) is the case of the
inclusion of a single point, and the CW approximation of a pair
(`TauCeti.exists_relativeCWComplex_cwApproximation_pair`) is the case of a CW approximation of a
subspace followed by its inclusion.

## Main definitions

* `TauCeti.arcAttachingMap y w`: the attaching map of an arc from `y` to `w`, and
  `Path.diskMap γ`: a path read on the `1`-disk, which extends it.
* `TopCat.Hom.cwApproximationArcMap f z`: the extension of `f` across the arcs at `z`.
* `TauCeti.relCWApproximationStage f z m`: stage `m + 1` of the tower, with its base point and its
  map to `X`.
* `TauCeti.relCWApproximationTower f z`: the tower, as a functor `ℕ ⥤ TopCat`, starting with `Z`
  twice.
* `TauCeti.relCWApproximation f z`: its colimit, with the inclusion
  `TauCeti.relCWApproximationIncl f z` of `Z` and the map `TauCeti.relCWApproximationMap f z` to
  `X`.
* `TauCeti.relCWApproximationRelativeCWComplex f z`: the categorical relative CW structure of the
  inclusion of `Z`.
* `TauCeti.relCWApproximationHomotopyGroupMulEquiv f z j`: for Hausdorff `Z` and `j ≥ 1`, the
  isomorphism of `πⱼ` of the colimit at the image of `z` with `πⱼ(X, f z)` induced by the map to
  `X`.

## Main results

* `TauCeti.relCWApproximationIncl_comp_relCWApproximationMap`: the map to `X` extends `f`.
* `TauCeti.bijective_homotopyGroupMap_relCWApproximationMap`: for Hausdorff `Z`, the map to `X` is
  bijective on `πₖ` for `k ≥ 1` at the image of `z`.
* `TauCeti.pathConnectedSpace_relCWApproximation`: for Hausdorff `Z` whose image lies in the path
  component of `f z`, the relative CW approximation is path-connected.
* `TauCeti.isWeakHomotopyEquivalence_relCWApproximationMap`: for Hausdorff `Z` and path-connected
  `X`, the map to `X` is a weak homotopy equivalence.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Proposition 4.13 (CW approximation), Example 4.14 (CW approximation of pairs) and
  Corollary 4.12.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Topology HomotopicalAlgebra
open scoped Topology.Homotopy unitInterval

namespace TauCeti

/-- The attaching map of an arc from `y` to `w`: the end of the boundary `S⁰` of the `1`-disk that
`TauCeti.diskHomeomorphCube` sends to `0` goes to `y`, and the other end goes to `w`. -/
@[expose] def arcAttachingMap {Y : TopCat.{u}} (y w : Y) : TopCat.diskBoundary.{u} 1 ⟶ Y :=
  TopCat.ofHom ⟨fun s ↦ if diskHomeomorphCube 1 (TopCat.diskBoundaryInclusion 1 s) 0 = 0 then y
    else w, continuous_of_discreteTopology (X := TopCat.diskBoundary.{u} 1)⟩

@[simp]
lemma arcAttachingMap_apply {Y : TopCat.{u}} (y w : Y) (s : TopCat.diskBoundary.{u} 1) :
    arcAttachingMap y w s =
      if diskHomeomorphCube 1 (TopCat.diskBoundaryInclusion 1 s) 0 = 0 then y else w :=
  (rfl)

/-- An arc from `y` to itself is attached along the constant map at `y`. -/
lemma arcAttachingMap_self {Y : TopCat.{u}} (y : Y) :
    arcAttachingMap y y = TopCat.ofHom (ContinuousMap.const _ y) := by
  ext s
  exact ite_self y

end TauCeti

namespace Path

open TauCeti

variable {X : TopCat.{u}} {a b : X}

/-- A path `γ` from `a` to `b`, read on the `1`-disk through `TauCeti.diskHomeomorphCube`. Its
restriction to the boundary `S⁰` of the disk is the attaching map `TauCeti.arcAttachingMap` of an
arc from `a` to `b` (`Path.diskBoundaryInclusion_comp_diskMap`). -/
def diskMap (γ : Path a b) : TopCat.disk.{u} 1 ⟶ X :=
  TopCat.ofHom (γ.toContinuousMap.comp
    ((ContinuousMap.eval 0).comp (diskHomeomorphCube 1).toContinuousMap))

@[simp]
lemma diskMap_apply (γ : Path a b) (s : TopCat.disk.{u} 1) :
    γ.diskMap s = γ (diskHomeomorphCube 1 s 0) :=
  (rfl)

/-- A path from `g y` to `g w`, read on the `1`-disk, restricts on the boundary `S⁰` to the arc from
`y` to `w` followed by `g`. -/
lemma diskBoundaryInclusion_comp_diskMap {Y : TopCat.{u}} (g : Y ⟶ X) {y w : Y}
    (γ : Path (g y) (g w)) :
    TopCat.diskBoundaryInclusion 1 ≫ γ.diskMap = arcAttachingMap y w ≫ g := by
  ext s
  -- The boundary `S⁰` goes to the boundary `{0, 1}` of the interval `I^(Fin 1)`.
  obtain ⟨i, hi⟩ := (diskHomeomorphCube_mem_boundary_iff _).2 ⟨s, rfl⟩
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, arcAttachingMap_apply,
    diskMap_apply]
  split_ifs with h
  · rw [h, γ.source]
  · rw [hi.resolve_left h, γ.target]

/-- A loop read on the `1`-disk as a path is the loop read on the disk as a generalized loop. -/
lemma diskMap_genLoopEquivOfUnique {x : X} (γ : Ω^ (Fin 1) X x) :
    (genLoopEquivOfUnique (Fin 1) γ).diskMap = GenLoop.diskMap γ := by
  ext s
  rw [diskMap_apply, GenLoop.diskMap_apply]
  -- The loop evaluates `γ` at the constant family of the coordinate, which is the point itself.
  exact congrArg γ (funext fun i ↦ by rw [Subsingleton.elim i 0])

end Path

namespace TauCeti

/-- The attaching maps of the arcs of CW approximation: an arc from `y` to `w`, once for every
point `w` of `Y` and every path in `X` from the image of `y` to the image of `w` under `g`. The arcs
from `y` to itself are circles at `y`, one for every loop of `X` at `g y`. -/
@[expose] def cwApproximationArcAttachingMap (X : TopCat.{u}) {Y : TopCat.{u}} (g : Y ⟶ X)
    (y : Y) : (Σ w : Y, Path (g y) (g w)) → (TopCat.diskBoundary.{u} 1 ⟶ Y) :=
  fun a ↦ arcAttachingMap y a.1

variable {Z X : TopCat.{u}} (f : Z ⟶ X) (z : Z)

/-- Extend `f` over the arcs attached at `z`, sending each arc along its indexing path. -/
abbrev _root_.TopCat.Hom.cwApproximationArcMap :
    cellAttachment (cwApproximationArcAttachingMap X f z) ⟶ X :=
  cellAttachmentLift _ f (fun a ↦ a.2.diskMap)
    fun a ↦ (Path.diskBoundaryInclusion_comp_diskMap f a.2).symm

/-- The stages of the tower of the relative CW approximation of `f : Z ⟶ X` built from `z`, each
with a base point and a map to `X`. `relCWApproximationStage f z m` is stage `m + 1` of the
tower, which starts with `Z`:

* stage `1` attaches an arc from `z` to every point `w` along every path from `f z` to `f w`,
  among them a circle at `z` for every loop of `X` at `f z`;
* stage `n + 1` is `TauCeti.cwApproximationStep` applied to stage `n`, for `n ≥ 1`.

The body is exposed so that each stage is a cell attachment to the previous one by definition. -/
@[expose] def relCWApproximationStage : ℕ → Σ Y : TopCat.{u}, Y × (Y ⟶ X) :=
  (f.cwApproximationArcMap z).delayedCWStage (cellAttachmentIncl _ z) 1

/-- The inclusion of `Z` into the first stage of the tower, which attaches arcs. -/
abbrev relCWApproximationStageZeroIncl : Z ⟶ (relCWApproximationStage f z 0).1 :=
  cellAttachmentIncl (cwApproximationArcAttachingMap X f z)

/-- The inclusion of each stage of the tower into the next. -/
abbrev relCWApproximationStageIncl (m : ℕ) :
    (relCWApproximationStage f z m).1 ⟶ (relCWApproximationStage f z (m + 1)).1 :=
  (f.cwApproximationArcMap z).delayedCWStageIncl (relCWApproximationStageZeroIncl f z z) 1 m

/-- The base point of the first stage is the image of `z`. -/
@[simp]
lemma relCWApproximationStageZeroIncl_apply :
    relCWApproximationStageZeroIncl f z z = (relCWApproximationStage f z 0).2.1 :=
  (rfl)

/-- The inclusion of each stage into the next preserves the base points. -/
@[simp]
lemma relCWApproximationStageIncl_basepoint (m : ℕ) :
    relCWApproximationStageIncl f z m (relCWApproximationStage f z m).2.1 =
      (relCWApproximationStage f z (m + 1)).2.1 :=
  (f.cwApproximationArcMap z).delayedCWStageIncl_basepoint _ 1 m

/-- The map of the first stage to `X` extends `f`. -/
@[reassoc (attr := simp)]
lemma relCWApproximationStageZeroIncl_comp :
    relCWApproximationStageZeroIncl f z ≫ (relCWApproximationStage f z 0).2.2 = f :=
  cellAttachmentIncl_lift _ _ _ _

/-- The map of each stage to `X` extends the map of the previous stage. -/
@[reassoc (attr := simp)]
lemma relCWApproximationStageIncl_comp (m : ℕ) :
    relCWApproximationStageIncl f z m ≫ (relCWApproximationStage f z (m + 1)).2.2 =
      (relCWApproximationStage f z m).2.2 :=
  (f.cwApproximationArcMap z).delayedCWStageIncl_comp _ 1 m

/-- The map of each stage to `X` sends the base point of the stage to `f z`. -/
@[simp]
lemma relCWApproximationStage_map_basepoint (m : ℕ) :
    (relCWApproximationStage f z m).2.2 (relCWApproximationStage f z m).2.1 = f z :=
  ((f.cwApproximationArcMap z).delayedCWStage_map_basepoint _ 1 m).trans
    (ConcreteCategory.congr_hom (relCWApproximationStageZeroIncl_comp f z) z)

/-- Every stage of the tower over a Hausdorff space is Hausdorff. -/
instance instT2SpaceRelCWApproximationStage [T2Space Z] (m : ℕ) :
    T2Space (relCWApproximationStage f z m).1 :=
  (f.cwApproximationArcMap z).instT2SpaceDelayedCWStage _ 1 m

/-- The tower of the relative CW approximation of `f` built from `z`, as a functor `ℕ ⥤ TopCat`:
`Z` twice, followed by the stages `TauCeti.relCWApproximationStage f z` and their inclusions.
Its object `m + 2` is stage `m + 1`. Step `m` of the tower attaches `m`-cells, and step `0`
attaches none. The body is exposed so that its objects are `Z` and the stages by definition. -/
@[expose] def relCWApproximationTower : ℕ ⥤ TopCat.{u} :=
  Functor.ofSequence (X := fun | 0 => Z | 1 => Z | m + 2 => (relCWApproximationStage f z m).1)
    fun
    | 0 => 𝟙 Z
    | 1 => relCWApproximationStageZeroIncl f z
    | m + 2 => relCWApproximationStageIncl f z m

/-- The step from `Z` to `Z` at the start of the tower is the identity. -/
@[simp]
lemma relCWApproximationTower_map_homOfLE_zero :
    (relCWApproximationTower f z).map (homOfLE (Order.le_succ 0)) = 𝟙 Z :=
  Functor.ofSequence_map_homOfLE_succ _ 0

/-- The step from `Z` to the first stage of the tower is the inclusion of `Z`. -/
@[simp]
lemma relCWApproximationTower_map_homOfLE_one :
    (relCWApproximationTower f z).map (homOfLE (Order.le_succ 1)) =
      relCWApproximationStageZeroIncl f z :=
  Functor.ofSequence_map_homOfLE_succ _ 1

/-- The step from stage `m + 1` to stage `m + 2` of the tower is the inclusion of the stages. -/
@[simp]
lemma relCWApproximationTower_map_homOfLE_succ (m : ℕ) :
    (relCWApproximationTower f z).map (homOfLE (Order.le_succ (m + 2))) =
      relCWApproximationStageIncl f z m :=
  Functor.ofSequence_map_homOfLE_succ _ (m + 2)

/-- The relative CW approximation of `f : Z ⟶ X` built from `z`: the colimit of the tower
`TauCeti.relCWApproximationTower f z`. The body is exposed so that the colimit inclusions of the
stages are maps into this space by definition. -/
@[expose] def relCWApproximation : TopCat.{u} :=
  colimit (relCWApproximationTower f z)

/-- The inclusion of `Z` into its relative CW approximation. -/
def relCWApproximationIncl : Z ⟶ relCWApproximation f z :=
  colimit.ι (relCWApproximationTower f z) 0

/-- The colimit inclusion of the second copy of `Z` in the tower is the inclusion of `Z`. -/
@[simp]
lemma colimit_ι_relCWApproximationTower_one :
    colimit.ι (relCWApproximationTower f z) 1 = relCWApproximationIncl f z := by
  -- The colimit relation for the identity step from `Z` to `Z`. Its indices (`Order.succ 0`) and
  -- objects (`Z`) agree with the goal's only up to unfolding, so it is rewritten in place and
  -- then closed by `exact`.
  have h := colimit.w (relCWApproximationTower f z) (homOfLE (Order.le_succ 0))
  rw [relCWApproximationTower_map_homOfLE_zero] at h
  exact (Category.id_comp _).symm.trans h

/-- The inclusion of `Z` factors through the first stage of the tower. -/
@[simp, reassoc]
lemma relCWApproximationStageZeroIncl_comp_colimit_ι :
    relCWApproximationStageZeroIncl f z ≫ colimit.ι (relCWApproximationTower f z) 2 =
      relCWApproximationIncl f z := by
  -- The colimit relation for the step from `Z` to the first stage, as in the previous lemma.
  have h := colimit.w (relCWApproximationTower f z) (homOfLE (Order.le_succ 1))
  rw [relCWApproximationTower_map_homOfLE_one, colimit_ι_relCWApproximationTower_one] at h
  exact h

/-- The maps of the tower to `X`. -/
private def towerToX : (m : ℕ) → ((relCWApproximationTower f z).obj m ⟶ X)
  | 0 => f
  | 1 => f
  | m + 2 => (relCWApproximationStage f z m).2.2

/-- The maps of the tower to `X`, as a cocone on the tower. -/
private def towerCocone : Cocone (relCWApproximationTower f z) where
  pt := X
  ι := NatTrans.ofSequence (towerToX f z) fun m ↦ by
    -- `Order.succ m` is `m + 1` on `ℕ`, so the tower lemmas apply up to unfolding.
    match m with
    | 0 =>
      refine (congrArg (· ≫ towerToX f z 1) (relCWApproximationTower_map_homOfLE_zero f z)).trans ?_
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    | 1 =>
      refine (congrArg (· ≫ towerToX f z 2) (relCWApproximationTower_map_homOfLE_one f z)).trans ?_
      exact (relCWApproximationStageZeroIncl_comp f z).trans (Category.comp_id _).symm
    | m + 2 =>
      refine (congrArg (· ≫ towerToX f z (m + 3))
        (relCWApproximationTower_map_homOfLE_succ f z m)).trans ?_
      exact (relCWApproximationStageIncl_comp f z m).trans (Category.comp_id _).symm

/-- The map from the relative CW approximation of `f` to `X`, induced by the maps of the stages. It
extends `f` (`TauCeti.relCWApproximationIncl_comp_relCWApproximationMap`). -/
def relCWApproximationMap : relCWApproximation f z ⟶ X :=
  colimit.desc _ (towerCocone f z)

/-- On each stage, the map `TauCeti.relCWApproximationMap f z` is the map of the stage. -/
@[simp, reassoc]
lemma colimit_ι_relCWApproximationMap (m : ℕ) :
    colimit.ι (relCWApproximationTower f z) (m + 2) ≫ relCWApproximationMap f z =
      (relCWApproximationStage f z m).2.2 :=
  colimit.ι_desc (towerCocone f z) (m + 2)

/-- **The relative CW approximation extends `f`.** -/
@[reassoc (attr := simp)]
theorem relCWApproximationIncl_comp_relCWApproximationMap :
    relCWApproximationIncl f z ≫ relCWApproximationMap f z = f :=
  colimit.ι_desc (towerCocone f z) 0

/-- The map `TauCeti.relCWApproximationMap f z` agrees with `f` on the points of `Z`. -/
@[simp]
theorem relCWApproximationMap_relCWApproximationIncl_apply (w : Z) :
    relCWApproximationMap f z (relCWApproximationIncl f z w) = f w :=
  ConcreteCategory.congr_hom (relCWApproximationIncl_comp_relCWApproximationMap f z) w

/-- The first step of the tower, from `Z` to `Z`, is an isomorphism. -/
private instance isIso_relCWApproximationTower_map_zero :
    IsIso ((relCWApproximationTower f z).map (homOfLE (Order.le_succ 0))) := by
  rw [relCWApproximationTower_map_homOfLE_zero]
  exact IsIso.id Z

/-- Step `m` of the tower attaches `m`-cells: none for `m = 0`, arcs for `m = 1`, and the cells
of the inductive step afterwards. -/
private def towerAttachCells : (m : ℕ) →
    AttachCells.{u} (TopCat.RelativeCWComplex.basicCell m)
      ((relCWApproximationTower f z).map (homOfLE (Order.le_succ m)))
  | 0 => AttachCells.ofIsIso _ _
  | 1 => (cellAttachmentAttachCells _).ofArrowIso
      (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
        rw [relCWApproximationTower_map_homOfLE_one]
        exact (Category.id_comp _).trans (Category.comp_id _).symm))
  | k + 2 => (cellAttachmentAttachCells _).ofArrowIso
      (Arrow.isoMk (Iso.refl _) (Iso.refl _) (by
        rw [relCWApproximationTower_map_homOfLE_succ]
        exact (Category.id_comp _).trans (Category.comp_id _).symm))

/-- **The relative CW approximation is a relative CW complex** over `Z`, in Mathlib's categorical
sense: step `m` of its tower attaches `m`-cells to the previous stage. -/
def relCWApproximationRelativeCWComplex :
    TopCat.RelativeCWComplex (relCWApproximationIncl f z) where
  F := relCWApproximationTower f z
  isoBot := Iso.refl _
  incl := (colimit.cocone (relCWApproximationTower f z)).ι
  isColimit := colimit.isColimit _
  fac := Category.id_comp _
  attachCells m _ := towerAttachCells f z m

/-- The relative CW approximation attaches no `0`-cells. -/
instance isEmpty_relCWApproximationRelativeCWComplex_attachCells_zero :
    IsEmpty ((relCWApproximationRelativeCWComplex f z).attachCells 0 (not_isMax 0)).ι :=
  -- By definition, step `0` of the structure is `towerAttachCells f z 0`, which is
  -- `AttachCells.ofIsIso`: it attaches no cells, since the first step of the tower is an identity.
  inferInstanceAs (IsEmpty (AttachCells.ofIsIso (TopCat.RelativeCWComplex.basicCell 0)
    ((relCWApproximationTower f z).map (homOfLE (Order.le_succ 0)))).ι)

/-- The relative CW approximation of a map out of a Hausdorff space is Hausdorff. -/
instance instT2SpaceRelCWApproximation [T2Space Z] : T2Space (relCWApproximation f z) :=
  (relCWApproximationRelativeCWComplex f z).t2Space

/-- **Every point of the relative CW approximation is joined to a point of `Z`**, for a map out of
a Hausdorff space: no `0`-cells are attached. -/
theorem exists_joined_relCWApproximationIncl [T2Space Z] (p : relCWApproximation f z) :
    ∃ w, Joined (relCWApproximationIncl f z w) p := by
  have hs := (relCWApproximationRelativeCWComplex f z).surjective_homotopyGroupMap (n := 0)
    (N := Fin 0) (fun m hm ↦ by obtain rfl := Nat.le_zero.1 hm; infer_instance) (by simp) z
  -- `π₀` is the set of path components.
  let e := homotopyGroupEquivZerothHomotopyOfIsEmpty (X := relCWApproximation f z) (Fin 0)
    (relCWApproximationIncl f z z)
  obtain ⟨c, hc⟩ := hs (e.symm (ZerothHomotopy.mk p))
  induction c using Quotient.inductionOn with | h γ => ?_
  have h := congrArg e hc
  rw [Equiv.apply_symm_apply, homotopyGroupEquivZerothHomotopyOfIsEmpty_map_mk] at h
  exact ⟨γ 0, Quotient.exact h⟩

/-- **A point of `Z` whose image is joined to `f z` is joined to `z` in the relative CW
approximation**, along the arc attached at the first stage for a path from `f z` to its image. -/
theorem joined_relCWApproximationIncl {w : Z} (h : Joined (f z) (f w)) :
    Joined (relCWApproximationIncl f z z) (relCWApproximationIncl f z w) := by
  let φ := cwApproximationArcAttachingMap X f z
  let i : Σ w : Z, Path (f z) (f w) := ⟨w, h.somePath⟩
  -- The ends of the arc are the points of `S⁰` sent to the ends `0` and `1` of the interval.
  have hend (t : I) (ht : t = 0 ∨ t = 1) : ∃ s : TopCat.diskBoundary.{u} 1,
      diskHomeomorphCube 1 (TopCat.diskBoundaryInclusion 1 s) = fun _ ↦ t := by
    have hmem : diskHomeomorphCube 1 ((diskHomeomorphCube 1).symm fun _ ↦ t) ∈
        Cube.boundary (Fin 1) := by
      rw [Homeomorph.apply_symm_apply]
      exact ⟨0, ht⟩
    obtain ⟨s, hs⟩ := (diskHomeomorphCube_mem_boundary_iff _).1 hmem
    exact ⟨s, by rw [hs, Homeomorph.apply_symm_apply]⟩
  obtain ⟨s₀, hs₀⟩ := hend 0 (Or.inl rfl)
  obtain ⟨s₁, hs₁⟩ := hend 1 (Or.inr rfl)
  have hcell (s : TopCat.diskBoundary.{u} 1) :
      cellAttachmentCell φ i (TopCat.diskBoundaryInclusion 1 s) =
        relCWApproximationStageZeroIncl f z (arcAttachingMap z w s) :=
    (ConcreteCategory.congr_hom (cellAttachment_boundary φ i) s).symm
  have h₀ := hcell s₀
  have h₁ := hcell s₁
  rw [arcAttachingMap_apply, hs₀, ite_eq_left rfl] at h₀
  rw [arcAttachingMap_apply, hs₁, ite_eq_right fun h ↦ by simpa using congrArg Subtype.val h] at h₁
  have hι (w : Z) : colimit.ι (relCWApproximationTower f z) 2
      (relCWApproximationStageZeroIncl f z w) = relCWApproximationIncl f z w :=
    ConcreteCategory.congr_hom (relCWApproximationStageZeroIncl_comp_colimit_ι f z) w
  have hJ := ((PathConnectedSpace.joined (TopCat.diskBoundaryInclusion 1 s₀)
    (TopCat.diskBoundaryInclusion 1 s₁)).map (cellAttachmentCell φ i).hom.continuous).map
      (colimit.ι (relCWApproximationTower f z) 2).hom.continuous
  rwa [h₀, h₁, hι, hι] at hJ

/-- **The relative CW approximation is path-connected** when the image of every point of the
Hausdorff space `Z` is joined to `f z`. -/
theorem pathConnectedSpace_relCWApproximation [T2Space Z] (hf : ∀ w, Joined (f z) (f w)) :
    PathConnectedSpace (relCWApproximation f z) where
  nonempty := ⟨relCWApproximationIncl f z z⟩
  joined p q := by
    have hz (p : relCWApproximation f z) : Joined (relCWApproximationIncl f z z) p := by
      obtain ⟨w, hw⟩ := exists_joined_relCWApproximationIncl f z p
      exact (joined_relCWApproximationIncl f z (hf w)).trans hw
    exact (hz p).symm.trans (hz q)

/-- **The relative CW approximation of a map out of a path-connected Hausdorff space is
path-connected.** -/
instance instPathConnectedSpaceRelCWApproximation [T2Space Z] [PathConnectedSpace Z] :
    PathConnectedSpace (relCWApproximation f z) :=
  pathConnectedSpace_relCWApproximation f z fun w ↦
    (PathConnectedSpace.joined z w).map f.hom.continuous

/-- The base point of each stage goes to the image of `z` in the relative CW approximation. -/
@[simp]
lemma colimit_ι_relCWApproximationStage_basepoint (m : ℕ) :
    colimit.ι (relCWApproximationTower f z) (m + 2) (relCWApproximationStage f z m).2.1 =
      relCWApproximationIncl f z z := by
  induction m with
  | zero => exact ConcreteCategory.congr_hom (relCWApproximationStageZeroIncl_comp_colimit_ι f z) z
  | succ m ih =>
    have h := colimit.w_apply (F := relCWApproximationTower f z) (homOfLE (Order.le_succ (m + 2)))
      (relCWApproximationStage f z m).2.1
    rw [relCWApproximationTower_map_homOfLE_succ] at h
    exact h.trans ih

/-- Stage `k + 1` of the tower maps onto `πₖ₊₁(X)`: stage `1` by its circles, the arcs from `z` to
itself, and stage `k + 2` by its spheres. Here `b` is the image of the base point of the stage,
that is `f z` (`TauCeti.relCWApproximationStage_map_basepoint`), under any name, passed through
`h`. -/
theorem surjective_homotopyGroupMap_relCWApproximationStage (k : ℕ) {b : X}
    (h : (relCWApproximationStage f z k).2.2 (relCWApproximationStage f z k).2.1 = b) :
    Function.Surjective
      (HomotopyGroup.map (N := Fin (k + 1)) (relCWApproximationStage f z k).2.2.hom h) := by
  rw [Nat.add_comm k 1]
  refine (HomotopyGroup.surjective_map_congr rfl rfl h).1
    ((f.cwApproximationArcMap z).surjective_homotopyGroupMap_delayedCWStage
      (relCWApproximationStageZeroIncl f z z) 1 k fun _ ↦ ?_)
  -- Each loop of `X` lifts to its arc from `z` to itself at the first stage, a circle at `z`.
  refine (HomotopyGroup.surjective_map_congr rfl
    (relCWApproximationStage_map_basepoint f z 0) rfl).1 ?_
  exact Quotient.ind fun γ ↦ mk_mem_range_homotopyGroupMap_of_cellAttachmentCell_comp
    (cwApproximationArcAttachingMap X f z) (i := ⟨z, genLoopEquivOfUnique (Fin 1) γ⟩)
    (arcAttachingMap_self z) _ _ γ
    ((cellAttachmentCell_lift _ _ _ _ _).trans (Path.diskMap_genLoopEquivOfUnique γ))

/-- Stage `k + 2` of the tower still maps onto `πₖ₊₁(X)`, since its map extends that of stage
`k + 1`. -/
theorem surjective_homotopyGroupMap_relCWApproximationStage_succ (k : ℕ) {b : X}
    (h : (relCWApproximationStage f z (k + 1)).2.2 (relCWApproximationStage f z (k + 1)).2.1 = b) :
    Function.Surjective
      (HomotopyGroup.map (N := Fin (k + 1)) (relCWApproximationStage f z (k + 1)).2.2.hom h) := by
  have h' : (relCWApproximationStage f z k).2.2 (relCWApproximationStage f z k).2.1 = b :=
    (ConcreteCategory.congr_hom (relCWApproximationStageIncl_comp f z k) _).symm.trans h
  have hcomp :
      HomotopyGroup.map (N := Fin (k + 1)) (relCWApproximationStage f z (k + 1)).2.2.hom h ∘
        HomotopyGroup.map (relCWApproximationStageIncl f z k).hom
          (relCWApproximationStageIncl_basepoint f z k) =
      HomotopyGroup.map (relCWApproximationStage f z k).2.2.hom h' :=
    HomotopyGroup.map_comp_map_of_comp_eq
      (congrArg TopCat.Hom.hom (relCWApproximationStageIncl_comp f z k)) _ _ _
  exact Function.Surjective.of_comp
    (hcomp ▸ surjective_homotopyGroupMap_relCWApproximationStage f z k h')

/-- The map of stage `k + 2` of the tower to `X` is injective on `πₖ₊₁` for a Hausdorff space `Z`:
its `(k + 2)`-cells kill the kernel. -/
theorem injective_homotopyGroupMap_relCWApproximationStage [T2Space Z] (k : ℕ) {b : X}
    (h : (relCWApproximationStage f z (k + 1)).2.2 (relCWApproximationStage f z (k + 1)).2.1 = b) :
    Function.Injective
      (HomotopyGroup.map (N := Fin (k + 1)) (relCWApproximationStage f z (k + 1)).2.2.hom h) := by
  refine (HomotopyGroup.injective_map_congr rfl rfl h).1
    ((f.cwApproximationArcMap z).bijective_homotopyGroupMap_delayedCWStage_of_lt
      (relCWApproximationStageZeroIncl f z z) 1 (k + 1) (k + 1) (by omega)
      (by intros; omega) fun _ ↦ ?_).injective
  exact surjective_homotopyGroupMap_relCWApproximationStage f z 0 rfl

/-- **The relative CW approximation is bijective on `πₖ₊₁`** at the image of `z`, for a map out of
a Hausdorff space. -/
theorem bijective_homotopyGroupMap_relCWApproximationMap [T2Space Z] (k : ℕ) :
    Function.Bijective
      (HomotopyGroup.map (N := Fin (k + 1)) (relCWApproximationMap f z).hom
        (rfl : (relCWApproximationMap f z).hom (relCWApproximationIncl f z z) = _)) := by
  -- Stage `k + 2` carries the cells of dimension at most `k + 2`, so it maps onto `πₖ₊₁` of the
  -- colimit, and its map to `X` is bijective on `πₖ₊₁`.
  rw [← colimit_ι_relCWApproximationStage_basepoint f z (k + 1)]
  exact (relCWApproximationRelativeCWComplex f z).bijective_homotopyGroupMap_of_incl_app_comp
    (n := k + 2) _ (colimit_ι_relCWApproximationMap f z (k + 1)) (by simp) _
    ⟨injective_homotopyGroupMap_relCWApproximationStage f z k _,
      surjective_homotopyGroupMap_relCWApproximationStage_succ f z k _⟩

/-- For `j ≥ 1`, the map `TauCeti.relCWApproximationMap f z` identifies `πⱼ` of the relative CW
approximation at the image of `z` with `πⱼ(X, f z)`, for a map out of a Hausdorff space. -/
def relCWApproximationHomotopyGroupMulEquiv [T2Space Z] (j : ℕ) [NeZero j] :
    π_ j (relCWApproximation f z) (relCWApproximationIncl f z z) ≃* π_ j X (f z) :=
  MulEquiv.ofBijective (HomotopyGroup.mapHom (relCWApproximationMap f z).hom
    (relCWApproximationMap_relCWApproximationIncl_apply f z z)) <| by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne j)
    exact (HomotopyGroup.bijective_map_congr rfl rfl _).1
      (bijective_homotopyGroupMap_relCWApproximationMap f z k)

/-- The isomorphism `TauCeti.relCWApproximationHomotopyGroupMulEquiv f z j` is the map induced by
`TauCeti.relCWApproximationMap f z`. -/
@[simp]
theorem relCWApproximationHomotopyGroupMulEquiv_apply [T2Space Z] (j : ℕ) [NeZero j]
    (c : π_ j (relCWApproximation f z) (relCWApproximationIncl f z z)) :
    relCWApproximationHomotopyGroupMulEquiv f z j c =
      HomotopyGroup.map (relCWApproximationMap f z).hom
        (relCWApproximationMap_relCWApproximationIncl_apply f z z) c :=
  HomotopyGroup.mapHom_apply _ _ c

/-- **Relative CW approximation** (Hatcher, Proposition 4.13 and Example 4.14). For a map
`f : Z ⟶ X` from a Hausdorff space to a path-connected space, the map
`TauCeti.relCWApproximationMap f z` from the relative CW complex `TauCeti.relCWApproximation f z`
over `Z` to `X`, which extends `f`, is a weak homotopy equivalence. The space `Z` need not be
path-connected. -/
theorem isWeakHomotopyEquivalence_relCWApproximationMap [T2Space Z] [PathConnectedSpace X] :
    (relCWApproximationMap f z).hom.IsWeakHomotopyEquivalence :=
  have := pathConnectedSpace_relCWApproximation f z fun _ ↦ PathConnectedSpace.joined _ _
  ContinuousMap.isWeakHomotopyEquivalence_of_forall_bijective_succ rfl
    (bijective_homotopyGroupMap_relCWApproximationMap f z)

end TauCeti
