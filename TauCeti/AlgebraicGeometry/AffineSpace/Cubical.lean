/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.Fibers.GenericPoint
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
import Mathlib.Tactic.ComputeDegree
import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.AlgebraicGeometry.Scheme.SectionValue
import TauCeti.Data.Fin.SuccAbove
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.RingTheory.RingHom.StandardSyntomic
import TauCeti.RingTheory.Syntomic.Hypersurface

/-!
# Faces, coordinate projections and connection maps of algebraic cubes

Use affine coordinates on the cube: the coordinate `t / (t - 1)` on `ℙ¹ \ {1}` sends
its zero and infinity faces to `0` and `1`, respectively. In these coordinates a face
inserts a constant, while a degeneracy on cycles comes from the projection forgetting
one coordinate. We construct the scheme maps, the cubical identities, and the pullback
that exhibits a coordinate projection as a relative affine line. The face inserting `a` in
coordinate `i` is the closed subscheme with equation `x_i - a`
(`AlgebraicGeometry.AffineSpace.ker_cubeFace`). These equations are compatible with
change of base and with the coordinate projections, and a face in a coordinate other than the one
deleted by a projection is the inverse image of the corresponding face of the smaller cube
(`AlgebraicGeometry.AffineSpace.isPullback_cubeFace_succAbove_cubeForget`). Over a locally
Noetherian base,
passing from a point to the generic point of its fibre under a coordinate projection raises the
dimension of its closure by one
(`AlgebraicGeometry.AffineSpace.height_eq_height_cubeForget_add_one`). The same holds for the map
which a coordinate projection induces on affine spaces over the two cubes
(`AlgebraicGeometry.AffineSpace.height_eq_height_map_cubeForget_add_one`).

A connection on cubical cycles comes from the maps `AlgebraicGeometry.AffineSpace.cubeConn`, which
replace two adjacent coordinates `x` and `y` by `x + y - x y`. We prove their identities with the
faces, the projections and each other. Away from the face `y = 1`, the inverse image of the face
`z = 1` in the combined coordinate `z = x + y - x y` is the face `x = 1`, as a scheme pullback
(`AlgebraicGeometry.AffineSpace.isPullback_morphismRestrict_cubeFace_castSucc_one_cubeConn`), and
away from the face `x = 1` it is the face `y = 1`
(`AlgebraicGeometry.AffineSpace.isPullback_morphismRestrict_cubeFace_succ_one_cubeConn`). The
connection maps are syntomic of relative dimension one, because they factor as a finite map, which
adjoins a root of a monic quadratic polynomial, followed by a coordinate projection. The dimension
formula at the generic points of the fibres follows
(`AlgebraicGeometry.AffineSpace.height_eq_height_cubeConn_add_one`).

The cube and its indexing conventions in the cycle construction are described in
Burgos Gil and Feliu, *Higher arithmetic Chow groups*, arXiv:0907.5169v1, §§1.6, 2.1.
The connection maps are those of the proof of Proposition 1.20 there.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.AffineSpace

universe u

variable {n : ℕ} {S T : Scheme.{u}}

/-- The face of the affine cube obtained by inserting the base section `a` into coordinate `i`.
The cubical zero and infinity faces are obtained by taking `a = 0` and `a = 1`. -/
def cubeFace (S : Scheme.{u}) (i : Fin (n + 1)) (a : Γ(S, ⊤)) :
    𝔸(ULift.{u} (Fin n); S) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); S) :=
  homOfVector (𝔸(ULift.{u} (Fin n); S) ↘ S) fun j ↦
    i.insertNth (α := fun _ ↦ Γ(𝔸(ULift.{u} (Fin n); S), ⊤))
      ((𝔸(ULift.{u} (Fin n); S) ↘ S).appTop a) (fun k ↦ coord S (ULift.up k)) j.down

/-- The projection underlying the `i`-th cubical degeneracy deletes coordinate `i`. -/
def cubeForget (S : Scheme.{u}) (i : Fin (n + 1)) :
    𝔸(ULift.{u} (Fin (n + 1)); S) ⟶ 𝔸(ULift.{u} (Fin n); S) :=
  reindex (ULift.up ∘ i.succAbove ∘ ULift.down) S

/-- The cubical projection is reindexing along the order-preserving inclusion omitting `i`. -/
lemma cubeForget_def (i : Fin (n + 1)) :
    cubeForget S i = reindex (ULift.up ∘ i.succAbove ∘ ULift.down) S :=
  (rfl)

/-- The coordinate formula defining a face via the universal property of affine space. -/
lemma cubeFace_def (i : Fin (n + 1)) (a : Γ(S, ⊤)) :
    cubeFace S i a = homOfVector (𝔸(ULift.{u} (Fin n); S) ↘ S) (fun j ↦
      i.insertNth (α := fun _ ↦ Γ(𝔸(ULift.{u} (Fin n); S), ⊤))
        ((𝔸(ULift.{u} (Fin n); S) ↘ S).appTop a) (fun k ↦ coord S (ULift.up k)) j.down) :=
  (rfl)

instance (i : Fin (n + 1)) (a : Γ(S, ⊤)) : (cubeFace S i a).IsOver S where
  comp_over := homOfVector_over _ _

instance (i : Fin (n + 1)) : (cubeForget S i).IsOver S where
  comp_over := reindex_over _ _

/-- The inserted coordinate is pulled back from the base. -/
@[simp]
lemma cubeFace_appTop_coord_self (i : Fin (n + 1)) (a : Γ(S, ⊤)) :
    (cubeFace S i a).appTop (coord S (ULift.up i)) = (𝔸(ULift.{u} (Fin n); S) ↘ S).appTop a := by
  simp [cubeFace]

/-- Every coordinate other than the inserted one is pulled back to its original position. -/
@[simp]
lemma cubeFace_appTop_coord_succAbove (i : Fin (n + 1)) (a : Γ(S, ⊤)) (j : Fin n) :
    (cubeFace S i a).appTop (coord S (ULift.up (i.succAbove j))) = coord S (ULift.up j) := by
  simp [cubeFace]

/-- The pullback of a coordinate along the cubical projection is the corresponding undeleted
coordinate. -/
@[simp]
lemma cubeForget_appTop_coord (i : Fin (n + 1)) (j : ULift.{u} (Fin n)) :
    (cubeForget S i).appTop (coord S j) = coord S (ULift.up (i.succAbove j.down)) :=
  reindex_appTop_coord _ _ _

/-- The coordinates pulled back along a face are the original ones with the base section
inserted. -/
lemma cubeFace_appTop_coord (i : Fin (n + 1)) (a : Γ(S, ⊤)) (j : ULift.{u} (Fin (n + 1))) :
    (cubeFace S i a).appTop (coord S j) =
      i.insertNth (α := fun _ ↦ Γ(𝔸(ULift.{u} (Fin n); S), ⊤))
        ((𝔸(ULift.{u} (Fin n); S) ↘ S).appTop a) (fun k ↦ coord S (ULift.up k)) j.down :=
  homOfVector_appTop_coord _ _ _

/-- Postcomposing with a cube face inserts the corresponding base section into the tuple of
pulled-back coordinates. -/
lemma comp_cubeFace_appTop_coord (i : Fin (n + 1)) (a : Γ(S, ⊤)) {X : Scheme.{u}}
    (f : X ⟶ 𝔸(ULift.{u} (Fin n); S)) (j : ULift.{u} (Fin (n + 1))) :
    (f ≫ cubeFace S i a).appTop (coord S j) =
      i.insertNth (α := fun _ ↦ Γ(X, ⊤)) ((f ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S).appTop a)
        (fun k ↦ f.appTop (coord S (ULift.up k))) j.down := by
  obtain ⟨j⟩ := j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
  · simp only [Fin.insertNth_apply_same, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      cubeFace_appTop_coord_self]
  · simp only [Fin.insertNth_apply_succAbove, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      cubeFace_appTop_coord_succAbove]

/-- Inserting a coordinate and forgetting that same coordinate gives the identity. -/
@[reassoc (attr := simp)]
lemma cubeFace_cubeForget (i : Fin (n + 1)) (a : Γ(S, ⊤)) :
    cubeFace S i a ≫ cubeForget S i = 𝟙 𝔸(ULift.{u} (Fin n); S) := by
  apply hom_ext (by simp)
  intro j
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeForget_appTop_coord,
    cubeFace_appTop_coord_succAbove, Scheme.Hom.id_appTop]
  rfl

/-- Inserting two face coordinates is independent of the order, with the indices adjusted. -/
@[reassoc]
lemma cubeFace_cubeFace (i : Fin (n + 2)) (j : Fin (n + 1)) (a b : Γ(S, ⊤)) :
    cubeFace S j b ≫ cubeFace S i a =
      cubeFace S (j.predAbove i) a ≫ cubeFace S (i.succAbove j) b := by
  apply hom_ext (by simp)
  intro k
  simp only [comp_cubeFace_appTop_coord, comp_over, cubeFace_appTop_coord]
  rw [Fin.insertNth_insertNth]

/-- Deleting two cubical coordinates is independent of the order, with the indices adjusted. -/
@[reassoc]
lemma cubeForget_cubeForget (i : Fin (n + 2)) (j : Fin (n + 1)) :
    cubeForget S i ≫ cubeForget S j =
      cubeForget S (i.succAbove j) ≫ cubeForget S (j.predAbove i) := by
  apply hom_ext (by simp)
  intro k
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeForget_appTop_coord,
    Fin.succAbove_succAbove_succAbove_predAbove]

/-- Deleting two coordinates `i ≤ l` of the smaller cube in either order. -/
@[reassoc]
lemma cubeForget_castSucc_cubeForget_of_le {i l : Fin (n + 1)} (h : i ≤ l) :
    cubeForget S i.castSucc ≫ cubeForget S l = cubeForget S l.succ ≫ cubeForget S i := by
  rw [cubeForget_cubeForget, Fin.succAbove_castSucc_of_le _ _ h, Fin.predAbove_castSucc_of_le _ _ h]

/-- Inserting a face and deleting a different coordinate commute after reindexing. -/
@[reassoc]
lemma cubeFace_cubeForget_succAbove (i : Fin (n + 2)) (j : Fin (n + 1)) (a : Γ(S, ⊤)) :
    cubeFace S (i.succAbove j) a ≫ cubeForget S i =
      cubeForget S (j.predAbove i) ≫ cubeFace S j a := by
  apply hom_ext (by simp)
  rintro ⟨k⟩
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨k, rfl⟩
  · simp only [comp_cubeFace_appTop_coord, Fin.insertNth_apply_same, comp_over]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeForget_appTop_coord, ULift.down_up,
      cubeFace_appTop_coord_self]
  · simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeForget_appTop_coord,
      ← Fin.succAbove_succAbove_succAbove_predAbove i j k, cubeFace_appTop_coord_succAbove]

/-- Cube faces commute with change of base, with the inserted section pulled back to the new
base. In particular this applies to insertion at `0` and `1`. -/
@[reassoc]
lemma map_cubeFace (i : Fin (n + 1)) (a : Γ(T, ⊤)) (f : S ⟶ T) :
    map (ULift.{u} (Fin n)) f ≫ cubeFace T i a =
      cubeFace S i (f.appTop a) ≫ map (ULift.{u} (Fin (n + 1))) f := by
  apply hom_ext (by simp)
  rintro ⟨k⟩
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
  · rw [comp_cubeFace_appTop_coord, Fin.insertNth_apply_same, map_over]
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord,
      cubeFace_appTop_coord_self]
  · simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord,
      cubeFace_appTop_coord_succAbove]

/-- Insertion of a base section into a cubical coordinate is cartesian under change of base. -/
lemma isPullback_map_cubeFace (i : Fin (n + 1)) (a : Γ(T, ⊤)) (f : S ⟶ T) :
    IsPullback (map (ULift.{u} (Fin n)) f) (cubeFace S i (f.appTop a))
      (cubeFace T i a) (map (ULift.{u} (Fin (n + 1))) f) :=
  .of_bot (by simpa only [comp_over] using isPullback_map (n := ULift.{u} (Fin n)) f)
    (map_cubeFace i a f) (isPullback_map f)

/-- Coordinate projections of cubes commute with change of base. -/
@[reassoc]
lemma map_cubeForget (i : Fin (n + 1)) (f : S ⟶ T) :
    map (ULift.{u} (Fin (n + 1))) f ≫ cubeForget T i =
      cubeForget S i ≫ map (ULift.{u} (Fin n)) f := by
  simp only [cubeForget_def, map_reindex]

/-- The square of coordinate projections of cubes under a change of base is cartesian. -/
lemma isPullback_map_cubeForget (i : Fin (n + 1)) (f : S ⟶ T) :
    IsPullback (map (ULift.{u} (Fin (n + 1))) f) (cubeForget S i)
      (cubeForget T i) (map (ULift.{u} (Fin n)) f) :=
  .of_bot (by simpa only [comp_over] using isPullback_map (n := ULift.{u} (Fin (n + 1))) f)
    (map_cubeForget i f) (isPullback_map f)

/-- The two opposite faces of the cube in a given coordinate are disjoint. -/
lemma disjoint_range_cubeFace (S : Scheme.{u}) (i : Fin (n + 1)) :
    Disjoint (Set.range (cubeFace S i 0)) (Set.range (cubeFace S i 1)) := by
  -- The coordinate `x_i` vanishes on the face at `0` and is invertible on the face at `1`.
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  have hx : cubeFace S i 0 x ∉ 𝔸(ULift.{u} (Fin (n + 1)); S).basicOpen (coord S (ULift.up i)) := by
    rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top, cubeFace_appTop_coord_self,
      map_zero, Scheme.basicOpen_zero]
    exact TopologicalSpace.Opens.mem_bot.mp
  refine hx (hy ▸ ?_)
  rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top, cubeFace_appTop_coord_self,
    map_one, Scheme.basicOpen_of_isUnit _ isUnit_one]
  exact TopologicalSpace.Opens.mem_top _

/-- Keeping all but coordinate `i` and keeping just `i` exhibits the cube as a product over `S`
with an affine line. -/
lemma isPullback_cubeForget (i : Fin (n + 1)) :
    IsPullback (cubeForget S i) (reindex (fun _ : ULift.{u} (Fin 1) ↦ ULift.up i) S)
      (𝔸(ULift.{u} (Fin n); S) ↘ S) (𝔸(ULift.{u} (Fin 1); S) ↘ S) := by
  let p := reindex (fun _ : ULift.{u} (Fin 1) ↦ ULift.up i) S
  have hw : cubeForget S i ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = p ≫ 𝔸(ULift.{u} (Fin 1); S) ↘ S := by
    simp [p]
  refine IsPullback.of_isLimit (c := PullbackCone.mk (cubeForget S i) p hw) ?_
  refine PullbackCone.IsLimit.mk hw (fun s ↦ homOfVector (s.fst ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S)
    (fun j ↦ i.insertNth (α := fun _ ↦ Γ(s.pt, ⊤))
      (s.snd.appTop (coord S (ULift.up (0 : Fin 1))))
      (fun k ↦ s.fst.appTop (coord S (ULift.up k))) j.down)) ?_ ?_ ?_
  · intro s
    apply hom_ext (by simp)
    intro j
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeForget_appTop_coord,
      homOfVector_appTop_coord, Fin.insertNth_apply_succAbove]
  · intro s
    apply hom_ext (by simpa [p] using s.condition)
    intro j
    have hj : j = ULift.up 0 := Subsingleton.elim _ _
    subst j
    simp only [p, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
      homOfVector_appTop_coord, Fin.insertNth_apply_same]
  · intro s m hf hg
    apply hom_ext
    · rw [homOfVector_over, ← hf, Category.assoc, comp_over (f := cubeForget S i)]
    · rintro ⟨j⟩
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
      · simpa only [p, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
          homOfVector_appTop_coord, ULift.down_up, Fin.insertNth_apply_same] using
          congrArg (fun g ↦ g.appTop (coord S (ULift.up (0 : Fin 1)))) hg
      · simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeForget_appTop_coord,
          homOfVector_appTop_coord, ULift.down_up, Fin.insertNth_apply_succAbove] using
          congrArg (fun g ↦ g.appTop (coord S (ULift.up j))) hf

/-- A cubical coordinate projection is smooth of relative dimension one. -/
instance (i : Fin (n + 1)) : SmoothOfRelativeDimension 1 (cubeForget S i) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (isPullback_cubeForget (S := S) i).flip
    (smoothOfRelativeDimension_fin 1)

instance (i : Fin (n + 1)) : Smooth (cubeForget S i) :=
  SmoothOfRelativeDimension.smooth 1 _

/-- The fibres of a cubical coordinate projection are affine lines, so they are geometrically
integral. -/
instance (i : Fin (n + 1)) : GeometricallyIntegral (cubeForget S i) :=
  MorphismProperty.of_isPullback (isPullback_cubeForget (S := S) i).flip inferInstance

/-- A cube face is a closed immersion: it is a section of the separated coordinate projection. -/
instance (i : Fin (n + 1)) (a : Γ(S, ⊤)) : IsClosedImmersion (cubeFace S i a) :=
  (cubeFace S i a).isClosedImmersion_of_comp_eq_id (cubeFace_cubeForget i a)

/-- The equation of the face `cubeFace S i a`: the function `x_i - a` on the affine cube. -/
def cubeFaceEquation (S : Scheme.{u}) (i : Fin (n + 1)) (a : Γ(S, ⊤)) :
    Γ(𝔸(ULift.{u} (Fin (n + 1)); S), ⊤) :=
  coord S (ULift.up i) - (𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S).appTop a

/-- The equation of a face is the difference of the coordinate and the inserted section. -/
lemma cubeFaceEquation_def (i : Fin (n + 1)) (a : Γ(S, ⊤)) :
    cubeFaceEquation S i a =
      coord S (ULift.up i) - (𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S).appTop a :=
  (rfl)

/-- A face pulls the function on the cube induced by a function `b` on the base back to the function
on the smaller cube induced by `b`. -/
@[simp]
lemma cubeFace_appTop_over_appTop (i : Fin (n + 1)) (a b : Γ(S, ⊤)) :
    (cubeFace S i a).appTop ((𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S).appTop b) =
      (𝔸(ULift.{u} (Fin n); S) ↘ S).appTop b := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, comp_over]

/-- A coordinate projection pulls the function on the smaller cube induced by a function `b` on the
base back to the function on the cube induced by `b`. -/
@[simp]
lemma cubeForget_appTop_over_appTop (i : Fin (n + 1)) (b : Γ(S, ⊤)) :
    (cubeForget S i).appTop ((𝔸(ULift.{u} (Fin n); S) ↘ S).appTop b) =
      (𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S).appTop b := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, comp_over]

/-- The equation of a face vanishes on that face. -/
@[simp]
lemma cubeFace_appTop_cubeFaceEquation_self (i : Fin (n + 1)) (a : Γ(S, ⊤)) :
    (cubeFace S i a).appTop (cubeFaceEquation S i a) = 0 := by
  rw [cubeFaceEquation_def, map_sub, cubeFace_appTop_coord_self, cubeFace_appTop_over_appTop,
    sub_self]

/-- The equation of a face in another coordinate restricts to the equation of the corresponding
face of the smaller cube. -/
@[simp]
lemma cubeFace_appTop_cubeFaceEquation_succAbove (i : Fin (n + 2)) (j : Fin (n + 1))
    (a b : Γ(S, ⊤)) :
    (cubeFace S i a).appTop (cubeFaceEquation S (i.succAbove j) b) = cubeFaceEquation S j b := by
  rw [cubeFaceEquation_def, cubeFaceEquation_def, map_sub, cubeFace_appTop_coord_succAbove,
    cubeFace_appTop_over_appTop]

/-- The equation of a face pulls back along a coordinate projection to the equation of the
corresponding face of the larger cube. -/
@[simp]
lemma cubeForget_appTop_cubeFaceEquation (l : Fin (n + 2)) (i : Fin (n + 1)) (a : Γ(S, ⊤)) :
    (cubeForget S l).appTop (cubeFaceEquation S i a) = cubeFaceEquation S (l.succAbove i) a := by
  rw [cubeFaceEquation_def, cubeFaceEquation_def, map_sub, cubeForget_appTop_coord,
    cubeForget_appTop_over_appTop]

/-- The equation of a face pulls back under change of base to the equation of the face with the
inserted section pulled back. -/
@[simp]
lemma map_appTop_cubeFaceEquation (i : Fin (n + 1)) (a : Γ(T, ⊤)) (f : S ⟶ T) :
    (map (ULift.{u} (Fin (n + 1))) f).appTop (cubeFaceEquation T i a) =
      cubeFaceEquation S i (f.appTop a) := by
  rw [cubeFaceEquation_def, cubeFaceEquation_def, map_sub, map_appTop_coord,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, map_over, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

/-- Let `s` be a section of the projection forgetting the coordinate `x_i`. A morphism to the cube
factors through `s`, by forgetting that coordinate, if the equation of `s` vanishes along it: this
is the difference of `x_i` and the function on the smaller cube to which `x_i` restricts. -/
lemma comp_cubeForget_comp_of_appTop_eq_zero {i : Fin (n + 1)}
    {s : 𝔸(ULift.{u} (Fin n); S) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); S)} (hs : s ≫ cubeForget S i = 𝟙 _)
    {X : Scheme.{u}} (f : X ⟶ 𝔸(ULift.{u} (Fin (n + 1)); S))
    (hf : f.appTop (coord S (ULift.up i) -
      (cubeForget S i).appTop (s.appTop (coord S (ULift.up i)))) = 0) :
    f ≫ cubeForget S i ≫ s = f := by
  apply hom_ext
  · rw [← comp_over (cubeForget S i) S]
    simp only [Category.assoc, reassoc_of% hs]
  · rintro ⟨k⟩
    rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨k, rfl⟩
    · rw [map_sub, sub_eq_zero] at hf
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hf]
    · have hk : s.appTop (coord S (ULift.up (i.succAbove k))) = coord S (ULift.up k) := by
        simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeForget_appTop_coord,
          Scheme.Hom.id_appTop, CommRingCat.id_apply] using
          congr(($hs).appTop (coord S (ULift.up k)))
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hk, cubeForget_appTop_coord]

/-- The equation of a face is that of the section of the projection forgetting its coordinate. -/
private lemma cubeFaceEquation_eq_sub (i : Fin (n + 1)) (a : Γ(S, ⊤)) :
    cubeFaceEquation S i a = coord S (ULift.up i) -
      (cubeForget S i).appTop ((cubeFace S i a).appTop (coord S (ULift.up i))) := by
  rw [cubeFaceEquation_def, cubeFace_appTop_coord_self,
    cubeForget_appTop_over_appTop]

/-- A morphism to the cube along which the equation of a face vanishes factors through that face,
by forgetting the coordinate of the face. -/
lemma comp_cubeForget_cubeFace_of_appTop_eq_zero {i : Fin (n + 1)} {a : Γ(S, ⊤)} {X : Scheme.{u}}
    (f : X ⟶ 𝔸(ULift.{u} (Fin (n + 1)); S)) (hf : f.appTop (cubeFaceEquation S i a) = 0) :
    f ≫ cubeForget S i ≫ cubeFace S i a = f :=
  comp_cubeForget_comp_of_appTop_eq_zero (cubeFace_cubeForget i a) f
    (by rwa [← cubeFaceEquation_eq_sub])

/-- Let `g` be a morphism of cubes which restricts to a morphism `g'` from a face of the source to a
face of the target. If the equation of the face of the target pulls back along `g` to the equation
of the face of the source, then the face of the source is the inverse image of the face of the
target, as a scheme pullback. -/
lemma isPullback_cubeFace_of_appTop_cubeFaceEquation {m : ℕ} {i : Fin (m + 1)} {l : Fin (n + 1)}
    {a : Γ(S, ⊤)} {b : Γ(T, ⊤)}
    {g : 𝔸(ULift.{u} (Fin (m + 1)); S) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); T)}
    {g' : 𝔸(ULift.{u} (Fin m); S) ⟶ 𝔸(ULift.{u} (Fin n); T)}
    (w : cubeFace S i a ≫ g = g' ≫ cubeFace T l b)
    (hg : g.appTop (cubeFaceEquation T l b) = cubeFaceEquation S i a) :
    IsPullback (cubeFace S i a) g' g (cubeFace T l b) := by
  have fac (s : PullbackCone g (cubeFace T l b)) :
      s.fst ≫ cubeForget S i ≫ cubeFace S i a = s.fst := by
    refine comp_cubeForget_cubeFace_of_appTop_eq_zero s.fst ?_
    rw [← hg, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, s.condition,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeFace_appTop_cubeFaceEquation_self,
      map_zero]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w (fun s ↦ s.fst ≫ cubeForget S i)
    (fun s ↦ by simpa only [Category.assoc] using fac s) ?_ ?_)
  · intro s
    apply (cancel_mono (cubeFace T l b)).mp
    rw [Category.assoc, ← w]
    simpa only [Category.assoc, reassoc_of% (fac s)] using s.condition
  · intro s m hm _
    simpa using congrArg (fun f ↦ f ≫ cubeForget S i) hm

/-- The ideal sheaf of a section `s` of the projection forgetting the coordinate `x_i` is generated
by its equation, the difference of `x_i` and the function on the smaller cube to which `x_i`
restricts. -/
lemma ker_of_comp_cubeForget_eq_id {i : Fin (n + 1)}
    {s : 𝔸(ULift.{u} (Fin n); S) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); S)}
    (hs : s ≫ cubeForget S i = 𝟙 _) :
    s.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span {(coord S (ULift.up i) -
      (cubeForget S i).appTop (s.appTop (coord S (ULift.up i))))}) := by
  set e := coord S (ULift.up i) - (cubeForget S i).appTop (s.appTop (coord S (ULift.up i))) with he
  refine le_antisymm ?_ ?_
  · -- The zero scheme of the equation factors through the section, by the projection.
    let f := (Scheme.IdealSheafData.ofIdealTop (Ideal.span {e})).subschemeι
    have hf : f.appTop e = 0 := by
      have h := (Scheme.IdealSheafData.ofIdealTop_le_ker_iff f (Ideal.span {e})).mp
        (Scheme.IdealSheafData.ker_subschemeι _).ge
      exact h (Ideal.mem_span_singleton_self _)
    have hfac : (f ≫ cubeForget S i) ≫ s = f :=
      (Category.assoc _ _ _).trans (comp_cubeForget_comp_of_appTop_eq_zero hs f hf)
    have hle := (f ≫ cubeForget S i).le_ker_comp s
    rwa [hfac, Scheme.IdealSheafData.ker_subschemeι] at hle
  · rw [Scheme.IdealSheafData.ofIdealTop_le_ker_iff, Ideal.span_singleton_le_iff_mem,
      RingHom.mem_ker, he, map_sub, ← CommRingCat.comp_apply (cubeForget S i).appTop,
      ← Scheme.Hom.comp_appTop, hs, Scheme.Hom.id_appTop, CommRingCat.id_apply, sub_self]

/-- The ideal sheaf of a face is generated by its equation. -/
lemma ker_cubeFace (i : Fin (n + 1)) (a : Γ(S, ⊤)) :
    (cubeFace S i a).ker =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {cubeFaceEquation S i a}) := by
  rw [ker_of_comp_cubeForget_eq_id (cubeFace_cubeForget i a), ← cubeFaceEquation_eq_sub]

/-- The points of a face are the zeros of its equation. -/
lemma mem_range_cubeFace_iff {i : Fin (n + 1)} {a : Γ(S, ⊤)}
    {y : 𝔸(ULift.{u} (Fin (n + 1)); S)} :
    y ∈ Set.range (cubeFace S i a) ↔
      y ∉ 𝔸(ULift.{u} (Fin (n + 1)); S).basicOpen (cubeFaceEquation S i a) :=
  (cubeFace S i a).mem_range_iff_of_ker_eq_ofIdealTop_span_singleton (ker_cubeFace i a)

/-- The points of a section of a coordinate projection are not generic in their fibre: the fibre is
an affine line, which contains other points. -/
lemma not_isFiberGenericPoint_of_comp_cubeForget_eq_id {i : Fin (n + 1)}
    {s : 𝔸(ULift.{u} (Fin n); S) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); S)}
    (hs : s ≫ cubeForget S i = 𝟙 _) (x : 𝔸(ULift.{u} (Fin n); S)) :
    ¬ (cubeForget S i).IsFiberGenericPoint (s x) := fun hx ↦ by
  have := s.isClosedImmersion_of_comp_eq_id hs
  have hs' (z) : cubeForget S i (s z) = z := TauCeti.AlgebraicGeometry.section_apply hs z
  have hc (b : Γ(S, ⊤)) (z) : cubeForget S i (cubeFace S i b z) = z :=
    TauCeti.AlgebraicGeometry.section_apply (cubeFace_cubeForget i b) z
  -- Otherwise the points over `x` on all faces in the direction `i` agree with `s x`.
  have h (b : Γ(S, ⊤)) : cubeFace S i b x = s x := by
    obtain ⟨z, hz⟩ := (hx.specializes (by rw [hs', hc]) : _ ⤳ cubeFace S i b x).mem_closed
      s.isClosedEmbedding.isClosed_range ⟨x, rfl⟩
    rw [← hz, ← hs' z, hz, hc]
  exact Set.disjoint_left.mp (disjoint_range_cubeFace S i) ⟨x, rfl⟩ ⟨x, (h 1).trans (h 0).symm⟩

/-- The points of a face are not generic in their fibre under the projection forgetting the
coordinate. -/
lemma not_isFiberGenericPoint_cubeFace (i : Fin (n + 1)) (a : Γ(S, ⊤))
    (x : 𝔸(ULift.{u} (Fin n); S)) :
    ¬ (cubeForget S i).IsFiberGenericPoint (cubeFace S i a x) :=
  not_isFiberGenericPoint_of_comp_cubeForget_eq_id (cubeFace_cubeForget i a) x

/-- **Dimension of a degenerate point.** Over a locally Noetherian base, the generic point `y` of a
fibre of a cubical coordinate projection satisfies `dim {y}⁻ = dim {π y}⁻ + 1`, for `π` the
projection. -/
theorem height_eq_height_cubeForget_add_one [IsLocallyNoetherian S] (i : Fin (n + 1))
    {y : 𝔸(ULift.{u} (Fin (n + 1)); S)} (hy : (cubeForget S i).IsFiberGenericPoint y) :
    Order.height y = Order.height (cubeForget S i y) + 1 := by
  have : IsLocallyNoetherian 𝔸(ULift.{u} (Fin (n + 1)); S) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S)
  refine le_antisymm (TauCeti.AlgebraicGeometry.height_le_height_add_of_relativeDimensionLE
    (cubeForget S i) 1 y) ?_
  -- The fibre is irreducible, so `y` specializes to the point over `π y` of the face at `0`, which
  -- is not generic in the fibre and so differs from `y`.
  have hsp : y ⤳ cubeFace S i 0 (cubeForget S i y) :=
    hy.specializes (TauCeti.AlgebraicGeometry.section_apply (cubeFace_cubeForget i 0) _)
  have hne : cubeFace S i 0 (cubeForget S i y) ≠ y := fun h ↦
    not_isFiberGenericPoint_cubeFace i 0 _ (h.symm ▸ hy)
  rw [← (cubeFace S i 0).height_apply_eq_height]
  exact Order.height_add_one_le (lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hsp)
    fun h ↦ hne (hsp.antisymm (Scheme.le_iff_specializes.mp h)).eq.symm)

/-- Exchanging the two affine factors identifies the map induced by a coordinate projection on
affine spaces over the cubes with the coordinate projection of the cubes over an affine space. -/
private lemma exists_isPullback_map_cubeForget_cubeForget (σ : Type u) (i : Fin (n + 1)) :
    ∃ (e' : 𝔸(σ; 𝔸(ULift.{u} (Fin (n + 1)); S)) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); 𝔸(σ; S)))
      (e : 𝔸(σ; 𝔸(ULift.{u} (Fin n); S)) ⟶ 𝔸(ULift.{u} (Fin n); 𝔸(σ; S))),
      IsIso e' ∧ IsIso e ∧
        IsPullback e' (map σ (cubeForget S i)) (cubeForget 𝔸(σ; S) i) e := by
  -- Both iterated affine spaces are the product of the two affine spaces over `S`.
  have H (m : ℕ) := isPullback_map (n := ULift.{u} (Fin m)) (𝔸(σ; S) ↘ S)
  have H' (m : ℕ) := (isPullback_map (n := σ) (𝔸(ULift.{u} (Fin m); S) ↘ S)).flip
  let e (m : ℕ) := (H' m).isoIsPullback _ _ (H m)
  refine ⟨(e (n + 1)).hom, (e n).hom, inferInstance, inferInstance, .of_horiz_isIso ⟨?_⟩⟩
  apply (H n).hom_ext
  · simp only [Category.assoc, ← map_cubeForget, e, IsPullback.isoIsPullback_hom_fst,
      IsPullback.isoIsPullback_hom_fst_assoc, map_over]
  · simp only [Category.assoc, comp_over, e, IsPullback.isoIsPullback_hom_snd, ← map_comp]

/-- The points of a section of the map induced by a coordinate projection on affine spaces over the
cubes are not generic in their fibre. -/
lemma not_isFiberGenericPoint_of_comp_map_cubeForget_eq_id {σ : Type u} {i : Fin (n + 1)}
    {s : 𝔸(σ; 𝔸(ULift.{u} (Fin n); S)) ⟶ 𝔸(σ; 𝔸(ULift.{u} (Fin (n + 1)); S))}
    (hs : s ≫ map σ (cubeForget S i) = 𝟙 _) (x : 𝔸(σ; 𝔸(ULift.{u} (Fin n); S))) :
    ¬ (map σ (cubeForget S i)).IsFiberGenericPoint (s x) := by
  obtain ⟨e', e, _, _, H⟩ := exists_isPullback_map_cubeForget_cubeForget (S := S) σ i
  have h := not_isFiberGenericPoint_of_comp_cubeForget_eq_id (s := inv e ≫ s ≫ e')
    (by rw [Category.assoc, Category.assoc, H.w, reassoc_of% hs, IsIso.inv_hom_id]) (e x)
  rwa [← Scheme.Hom.comp_apply, IsIso.hom_inv_id_assoc, Scheme.Hom.comp_apply,
    ← Scheme.Hom.isFiberGenericPoint_iff_of_isPullback H] at h

/-- **Dimension of a degenerate point, over an affine space.** Over a locally Noetherian base, the
generic point `y` of a fibre of the map `π` induced by a coordinate projection on affine spaces over
the cubes satisfies `dim {y}⁻ = dim {π y}⁻ + 1`. -/
theorem height_eq_height_map_cubeForget_add_one [IsLocallyNoetherian S] {σ : Type u} [Finite σ]
    (i : Fin (n + 1)) {y : 𝔸(σ; 𝔸(ULift.{u} (Fin (n + 1)); S))}
    (hy : (map σ (cubeForget S i)).IsFiberGenericPoint y) :
    Order.height y = Order.height (map σ (cubeForget S i) y) + 1 := by
  have : IsLocallyNoetherian 𝔸(σ; S) := LocallyOfFiniteType.isLocallyNoetherian (𝔸(σ; S) ↘ S)
  obtain ⟨e', e, _, _, H⟩ := exists_isPullback_map_cubeForget_cubeForget (S := S) σ i
  rw [← e'.height_apply_eq_height, ← e.height_apply_eq_height, ← Scheme.Hom.comp_apply, ← H.w,
    Scheme.Hom.comp_apply]
  exact height_eq_height_cubeForget_add_one i
    ((Scheme.Hom.isFiberGenericPoint_iff_of_isPullback H y).mp hy)

/-- The intersection of two faces in different coordinates is the double face, as a scheme
pullback. No disjointness or reducedness assumption on the base is needed. -/
lemma isPullback_cubeFace_cubeFace (i : Fin (n + 2)) (j : Fin (n + 1)) (a b : Γ(S, ⊤)) :
    IsPullback (cubeFace S j b) (cubeFace S (j.predAbove i) a)
      (cubeFace S i a) (cubeFace S (i.succAbove j) b) :=
  isPullback_cubeFace_of_appTop_cubeFaceEquation (cubeFace_cubeFace i j a b)
    (cubeFace_appTop_cubeFaceEquation_succAbove i j a b)

/-- A face in a coordinate other than the one deleted by a coordinate projection is the inverse
image of the corresponding face of the smaller cube, as a scheme pullback. -/
lemma isPullback_cubeFace_succAbove_cubeForget (l : Fin (n + 2)) (i : Fin (n + 1))
    (a : Γ(S, ⊤)) :
    IsPullback (cubeFace S (l.succAbove i) a) (cubeForget S (i.predAbove l))
      (cubeForget S l) (cubeFace S i a) :=
  isPullback_cubeFace_of_appTop_cubeFaceEquation (cubeFace_cubeForget_succAbove l i a)
    (cubeForget_appTop_cubeFaceEquation l i a)

/-! ### Connection maps

The operation `x + y - x y` on the affine line has unit `0` and absorbing element `1`, and it is
associative, since `1 - (x + y - x y) = (1 - x) (1 - y)`. Applying it to two adjacent coordinates
gives maps from larger to smaller cubes, whose restrictions to the faces are determined by these
properties. -/

/-- The map of affine cubes underlying the `i`-th connection map on cycles: it replaces the
coordinates `x` and `y` in positions `i` and `i + 1` by the single coordinate `x + y - x y`. -/
def cubeConn (S : Scheme.{u}) (i : Fin (n + 1)) :
    𝔸(ULift.{u} (Fin (n + 2)); S) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); S) :=
  homOfVector (𝔸(ULift.{u} (Fin (n + 2)); S) ↘ S) fun j ↦
    Fin.contractNth i.castSucc (fun x y ↦ x + y - x * y) (fun k ↦ coord S (ULift.up k)) j.down

/-- The coordinate formula defining a connection map via the universal property of affine space. -/
lemma cubeConn_def (i : Fin (n + 1)) :
    cubeConn S i = homOfVector (𝔸(ULift.{u} (Fin (n + 2)); S) ↘ S) (fun j ↦
      Fin.contractNth i.castSucc (fun x y ↦ x + y - x * y) (fun k ↦ coord S (ULift.up k)) j.down) :=
  (rfl)

instance (i : Fin (n + 1)) : (cubeConn S i).IsOver S where
  comp_over := homOfVector_over _ _

/-- The coordinates pulled back along a connection map are the original ones, with the entries `i`
and `i + 1` combined. -/
lemma cubeConn_appTop_coord (i : Fin (n + 1)) (j : ULift.{u} (Fin (n + 1))) :
    (cubeConn S i).appTop (coord S j) =
      Fin.contractNth i.castSucc (fun x y ↦ x + y - x * y) (fun k ↦ coord S (ULift.up k)) j.down :=
  homOfVector_appTop_coord _ _ _

/-- The combined coordinate is `x + y - x y`, for `x` and `y` the coordinates `i` and `i + 1`. -/
@[simp]
lemma cubeConn_appTop_coord_self (i : Fin (n + 1)) :
    (cubeConn S i).appTop (coord S (ULift.up i)) =
      coord S (ULift.up i.castSucc) + coord S (ULift.up i.succ) -
        coord S (ULift.up i.castSucc) * coord S (ULift.up i.succ) := by
  rw [cubeConn_appTop_coord, Fin.contractNth_apply_of_eq _ _ _ _ rfl]

/-- The coordinates other than the combined one are pulled back to the coordinates other than `i`
and `i + 1`, in order. -/
lemma cubeConn_appTop_coord_of_ne {i j : Fin (n + 1)} (h : j ≠ i) :
    (cubeConn S i).appTop (coord S (ULift.up j)) = coord S (ULift.up (i.succ.succAbove j)) := by
  rw [cubeConn_appTop_coord, Fin.contractNth_castSucc_eq_update_removeNth_succ,
    Function.update_of_ne h, Fin.removeNth_apply]

/-- The coordinates other than the combined one, indexed by the embedding omitting `i`, are pulled
back to the coordinates other than `i` and `i + 1`, in order. -/
@[simp]
lemma cubeConn_appTop_coord_succAbove (i : Fin (n + 1)) (k : Fin n) :
    (cubeConn S i).appTop (coord S (ULift.up (i.succAbove k))) =
      coord S (ULift.up (i.succ.succAbove (i.succAbove k))) :=
  cubeConn_appTop_coord_of_ne (Fin.succAbove_ne i k)

/-- Postcomposing with a connection map combines two adjacent entries of the tuple of pulled-back
coordinates. -/
lemma comp_cubeConn_appTop_coord (i : Fin (n + 1)) {X : Scheme.{u}}
    (f : X ⟶ 𝔸(ULift.{u} (Fin (n + 2)); S)) (j : ULift.{u} (Fin (n + 1))) :
    (f ≫ cubeConn S i).appTop (coord S j) =
      Fin.contractNth i.castSucc (fun x y ↦ x + y - x * y)
        (fun k ↦ f.appTop (coord S (ULift.up k))) j.down := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeConn_appTop_coord]
  exact congrFun (Fin.comp_contractNth _ _ (f := f.appTop) (fun x y ↦ by simp) _ _) _

/-- Connection maps of cubes commute with change of base. -/
@[reassoc]
lemma map_cubeConn (i : Fin (n + 1)) (f : S ⟶ T) :
    map (ULift.{u} (Fin (n + 2))) f ≫ cubeConn T i =
      cubeConn S i ≫ map (ULift.{u} (Fin (n + 1))) f := by
  apply hom_ext (by simp)
  intro j
  rw [comp_cubeConn_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  simp only [map_appTop_coord, cubeConn_appTop_coord]

/-- The square of connection maps of cubes under a change of base is cartesian. -/
lemma isPullback_map_cubeConn (i : Fin (n + 1)) (f : S ⟶ T) :
    IsPullback (map (ULift.{u} (Fin (n + 2))) f) (cubeConn S i)
      (cubeConn T i) (map (ULift.{u} (Fin (n + 1))) f) :=
  .of_bot (by simpa only [comp_over] using isPullback_map (n := ULift.{u} (Fin (n + 2))) f)
    (map_cubeConn i f) (isPullback_map f)

/-- On the face where the first combined coordinate is `0`, a connection map is the identity. -/
@[reassoc (attr := simp)]
lemma cubeFace_castSucc_zero_cubeConn (i : Fin (n + 1)) :
    cubeFace S i.castSucc 0 ≫ cubeConn S i = 𝟙 _ := by
  apply hom_ext (by simp)
  intro j
  simp only [comp_cubeConn_appTop_coord, cubeFace_appTop_coord, map_zero,
    Fin.contractNth_castSucc_insertNth_castSucc, zero_add, zero_mul, sub_zero,
    Function.update_eq_self, Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- On the face where the second combined coordinate is `0`, a connection map is the identity. -/
@[reassoc (attr := simp)]
lemma cubeFace_succ_zero_cubeConn (i : Fin (n + 1)) :
    cubeFace S i.succ 0 ≫ cubeConn S i = 𝟙 _ := by
  apply hom_ext (by simp)
  intro j
  simp only [comp_cubeConn_appTop_coord, cubeFace_appTop_coord, map_zero,
    Fin.contractNth_castSucc_eq_update_removeNth_succ, Fin.insertNth_apply_same, add_zero, mul_zero,
    sub_zero, Fin.insertNth_succ_apply_castSucc, Fin.removeNth_insertNth, Function.update_eq_self,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- On the face where the first combined coordinate is `1`, a connection map is the projection
forgetting the second one, followed by the face at `1`. -/
@[reassoc]
lemma cubeFace_castSucc_one_cubeConn (i : Fin (n + 1)) :
    cubeFace S i.castSucc 1 ≫ cubeConn S i = cubeForget S i ≫ cubeFace S i 1 := by
  apply hom_ext (by simp)
  intro j
  simp only [comp_cubeConn_appTop_coord, comp_cubeFace_appTop_coord, cubeFace_appTop_coord, map_one,
    Fin.contractNth_castSucc_insertNth_castSucc, one_mul, add_sub_cancel_right,
    cubeForget_appTop_coord, ← Fin.insertNth_removeNth]
  exact congrFun (congrArg (i.insertNth (α := fun _ ↦ _) 1)
    (funext fun k ↦ Fin.removeNth_apply i _ k)) _

/-- On the face where the second combined coordinate is `1`, a connection map is the projection
forgetting the first one, followed by the face at `1`. -/
@[reassoc]
lemma cubeFace_succ_one_cubeConn (i : Fin (n + 1)) :
    cubeFace S i.succ 1 ≫ cubeConn S i = cubeForget S i ≫ cubeFace S i 1 := by
  apply hom_ext (by simp)
  intro j
  simp only [comp_cubeConn_appTop_coord, comp_cubeFace_appTop_coord, cubeFace_appTop_coord, map_one,
    Fin.contractNth_castSucc_eq_update_removeNth_succ, Fin.insertNth_apply_same,
    Fin.removeNth_insertNth, mul_one, add_sub_cancel_left, cubeForget_appTop_coord,
    ← Fin.insertNth_removeNth]
  exact congrFun (congrArg (i.insertNth (α := fun _ ↦ _) 1)
    (funext fun k ↦ Fin.removeNth_apply i _ k)) _

/-- A face in a coordinate before the combined ones commutes with the connection map. -/
@[reassoc]
lemma cubeFace_castSucc_cubeConn_succ {j : Fin (n + 2)} {i : Fin (n + 1)} (h : j ≤ i.castSucc)
    (a : Γ(S, ⊤)) :
    cubeFace S j.castSucc a ≫ cubeConn S i.succ = cubeConn S i ≫ cubeFace S j a := by
  apply hom_ext (by simp)
  intro k
  simp only [comp_cubeConn_appTop_coord, comp_cubeFace_appTop_coord, cubeFace_appTop_coord,
    Fin.contractNth_succ_castSucc_insertNth_castSucc _ h, comp_over, cubeConn_appTop_coord]

/-- A face in a coordinate after the combined ones commutes with the connection map. -/
@[reassoc]
lemma cubeFace_succ_cubeConn_castSucc {j : Fin (n + 2)} {i : Fin (n + 1)} (h : i.castSucc < j)
    (a : Γ(S, ⊤)) :
    cubeFace S j.succ a ≫ cubeConn S i.castSucc = cubeConn S i ≫ cubeFace S j a := by
  apply hom_ext (by simp)
  intro k
  simp only [comp_cubeConn_appTop_coord, comp_cubeFace_appTop_coord, cubeFace_appTop_coord,
    Fin.contractNth_castSucc_castSucc_insertNth_succ _ h, comp_over, cubeConn_appTop_coord]

/-- The equation `z - 1` of the face at `1` in the combined coordinate `z = x + y - x y` pulls back
along a connection map to `-(x - 1) (y - 1)`: up to sign, it is the product of the equations of the
faces at `1` in the two coordinates that are combined. -/
@[simp]
lemma cubeConn_appTop_cubeFaceEquation_self_one (i : Fin (n + 1)) :
    (cubeConn S i).appTop (cubeFaceEquation S i 1) =
      -(cubeFaceEquation S i.castSucc 1 * cubeFaceEquation S i.succ 1) := by
  simp only [cubeFaceEquation_def, map_sub, map_one, cubeConn_appTop_coord_self]
  ring

/-- The equation of a face in a coordinate other than the combined one pulls back along a connection
map to the equation of the corresponding face of the larger cube. -/
lemma cubeConn_appTop_cubeFaceEquation_of_ne {i j : Fin (n + 1)} (h : j ≠ i) (a : Γ(S, ⊤)) :
    (cubeConn S i).appTop (cubeFaceEquation S j a) =
      cubeFaceEquation S (i.succ.succAbove j) a := by
  rw [cubeFaceEquation_def, cubeFaceEquation_def, map_sub, cubeConn_appTop_coord_of_ne h,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, comp_over]

/-- The equation of a face in a coordinate `i.succAbove k` other than the combined one `i` pulls
back along a connection map to the equation of the corresponding face of the larger cube. -/
@[simp]
lemma cubeConn_appTop_cubeFaceEquation_succAbove (i : Fin (n + 1)) (k : Fin n) (a : Γ(S, ⊤)) :
    (cubeConn S i).appTop (cubeFaceEquation S (i.succAbove k) a) =
      cubeFaceEquation S (i.succ.succAbove (i.succAbove k)) a :=
  cubeConn_appTop_cubeFaceEquation_of_ne (Fin.succAbove_ne i k) a

/-- The equation of a face in a coordinate before the combined one pulls back along a connection
map to the equation of the face in the same coordinate. -/
lemma cubeConn_succ_appTop_cubeFaceEquation {j : Fin (n + 2)} {i : Fin (n + 1)}
    (h : j ≤ i.castSucc) (a : Γ(S, ⊤)) :
    (cubeConn S i.succ).appTop (cubeFaceEquation S j a) = cubeFaceEquation S j.castSucc a := by
  have hj : j < i.succ := Fin.le_castSucc_iff.mp h
  rw [cubeConn_appTop_cubeFaceEquation_of_ne hj.ne, Fin.succAbove_succ_of_le _ _ hj.le]

/-- The equation of a face in a coordinate after the combined one pulls back along a connection
map to the equation of the face in the next coordinate. -/
lemma cubeConn_castSucc_appTop_cubeFaceEquation {j : Fin (n + 2)} {i : Fin (n + 1)}
    (h : i.castSucc < j) (a : Γ(S, ⊤)) :
    (cubeConn S i.castSucc).appTop (cubeFaceEquation S j a) = cubeFaceEquation S j.succ a := by
  rw [cubeConn_appTop_cubeFaceEquation_of_ne h.ne', Fin.succAbove_succ_of_lt _ _ h]

/-- Let `l` and `l'` be the two combined coordinates of a connection map `z = x + y - x y`. Away
from the face at `1` in the coordinate `l'`, the inverse image of the face `z = 1` is the face at
`1` in the coordinate `l`, as a scheme pullback. -/
private lemma isPullback_morphismRestrict_cubeFace_one_cubeConn_aux {i : Fin (n + 1)}
    {l l' : Fin (n + 2)}
    (w : cubeFace S l 1 ≫ cubeConn S i = cubeForget S i ≫ cubeFace S i 1)
    (h : (cubeConn S i).appTop (cubeFaceEquation S i 1) =
      -(cubeFaceEquation S l 1 * cubeFaceEquation S l' 1)) :
    letI U := 𝔸(ULift.{u} (Fin (n + 2)); S).basicOpen (cubeFaceEquation S l' 1)
    IsPullback (cubeFace S l 1 ∣_ U) ((cubeFace S l 1 ⁻¹ᵁ U).ι ≫ cubeForget S i)
      (U.ι ≫ cubeConn S i) (cubeFace S i 1) := by
  set U := 𝔸(ULift.{u} (Fin (n + 2)); S).basicOpen (cubeFaceEquation S l' 1)
  have H := isPullback_morphismRestrict (cubeFace S l 1) U
  have hu : IsUnit (U.ι.appTop (cubeFaceEquation S l' 1)) := by
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    exact Scheme.Hom.isUnit_appLE_of_le_preimage_basicOpen _ _ le_rfl U.ι_preimage_self.ge
  -- On `U` the equations `z - 1` and `x - 1` differ by a unit, so they generate the same ideal.
  refine isPullback_of_isClosedImmersion _ _ _ _ (by rw [H.w_assoc, w, Category.assoc]) ?_
  rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback _ H, Scheme.IdealSheafData.comap_comp,
    ker_cubeFace, ker_cubeFace]
  simp only [Scheme.IdealSheafData.comap_ofIdealTop, Ideal.map_span, Set.image_singleton]
  rw [h, map_neg, map_mul, Ideal.span_singleton_neg, Ideal.span_singleton_mul_right_unit hu]

/-- Away from the face `y = 1`, the inverse image of the face `z = 1` under a connection map
`z = x + y - x y` is the face `x = 1`, as a scheme pullback. -/
lemma isPullback_morphismRestrict_cubeFace_castSucc_one_cubeConn (i : Fin (n + 1)) :
    letI U := 𝔸(ULift.{u} (Fin (n + 2)); S).basicOpen (cubeFaceEquation S i.succ 1)
    IsPullback (cubeFace S i.castSucc 1 ∣_ U)
      ((cubeFace S i.castSucc 1 ⁻¹ᵁ U).ι ≫ cubeForget S i)
      (U.ι ≫ cubeConn S i) (cubeFace S i 1) :=
  isPullback_morphismRestrict_cubeFace_one_cubeConn_aux (cubeFace_castSucc_one_cubeConn i)
    (cubeConn_appTop_cubeFaceEquation_self_one i)

/-- Away from the face `x = 1`, the inverse image of the face `z = 1` under a connection map
`z = x + y - x y` is the face `y = 1`, as a scheme pullback. -/
lemma isPullback_morphismRestrict_cubeFace_succ_one_cubeConn (i : Fin (n + 1)) :
    letI U := 𝔸(ULift.{u} (Fin (n + 2)); S).basicOpen (cubeFaceEquation S i.castSucc 1)
    IsPullback (cubeFace S i.succ 1 ∣_ U)
      ((cubeFace S i.succ 1 ⁻¹ᵁ U).ι ≫ cubeForget S i)
      (U.ι ≫ cubeConn S i) (cubeFace S i 1) :=
  isPullback_morphismRestrict_cubeFace_one_cubeConn_aux (cubeFace_succ_one_cubeConn i)
    (by rw [cubeConn_appTop_cubeFaceEquation_self_one, mul_comm])

/-- Two connection maps commute, up to reindexing. For `i = j` this is the associativity of
`x + y - x y`. -/
@[reassoc]
lemma cubeConn_cubeConn {i j : Fin (n + 1)} (h : i ≤ j) :
    cubeConn S i.castSucc ≫ cubeConn S j = cubeConn S j.succ ≫ cubeConn S i := by
  apply hom_ext (by simp)
  intro k
  simp only [comp_cubeConn_appTop_coord, cubeConn_appTop_coord]
  have : Std.Associative fun x y : Γ(𝔸(ULift.{u} (Fin (n + 3)); S), ⊤) ↦ x + y - x * y :=
    ⟨fun x y z ↦ by ring⟩
  exact congrFun (Fin.contractNth_contractNth h _) _

/-- Combining two coordinates and then forgetting the result is forgetting both. -/
@[reassoc]
lemma cubeConn_cubeForget_self (i : Fin (n + 1)) :
    cubeConn S i ≫ cubeForget S i = cubeForget S i.castSucc ≫ cubeForget S i := by
  apply hom_ext (by simp)
  rintro ⟨k⟩
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeForget_appTop_coord,
    cubeConn_appTop_coord_succAbove]
  -- The two faces `i.succ` and `i.castSucc` differ only at `i`.
  have h := Fin.val_ne_of_ne (Fin.succAbove_ne i k)
  congr 2
  ext
  simp only [Fin.val_succAbove, Fin.val_succ, Fin.val_castSucc] at h ⊢
  split_ifs at h ⊢ <;> omega

/-- A connection map commutes with forgetting a coordinate if combining two entries of a tuple
commutes with inserting an entry in the corresponding positions. -/
private lemma cubeConn_cubeForget_of_contractNth_insertNth {j : Fin (n + 2)} {j' : Fin (n + 3)}
    {i : Fin (n + 1)} {i' : Fin (n + 2)}
    (h : ∀ (x : Γ(𝔸(ULift.{u} (Fin (n + 3)); S), ⊤)) (c : Fin (n + 2) → _),
      Fin.contractNth i'.castSucc (fun x y ↦ x + y - x * y) (j'.insertNth (α := fun _ ↦ _) x c) =
        j.insertNth x (Fin.contractNth i.castSucc (fun x y ↦ x + y - x * y) c)) :
    cubeConn S i' ≫ cubeForget S j = cubeForget S j' ≫ cubeConn S i := by
  apply hom_ext (by simp)
  rintro ⟨k⟩
  let c : Fin (n + 3) → Γ(𝔸(ULift.{u} (Fin (n + 3)); S), ⊤) := fun k ↦ coord S (ULift.up k)
  have hc := h (c j') (j'.removeNth c)
  rw [Fin.insertNth_self_removeNth] at hc
  rw [comp_cubeConn_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    cubeForget_appTop_coord, cubeConn_appTop_coord, congrFun hc (j.succAbove k),
    Fin.insertNth_apply_succAbove]
  simp only [cubeForget_appTop_coord]
  exact congr(Fin.contractNth i.castSucc _ $(funext fun l ↦ Fin.removeNth_apply _ c l) k)

/-- Forgetting a coordinate before the combined ones commutes with the connection map. -/
@[reassoc]
lemma cubeConn_succ_cubeForget {j : Fin (n + 2)} {i : Fin (n + 1)} (h : j ≤ i.castSucc) :
    cubeConn S i.succ ≫ cubeForget S j = cubeForget S j.castSucc ≫ cubeConn S i :=
  cubeConn_cubeForget_of_contractNth_insertNth
    (Fin.contractNth_succ_castSucc_insertNth_castSucc _ h)

/-- Forgetting a coordinate after the combined ones commutes with the connection map. -/
@[reassoc]
lemma cubeConn_castSucc_cubeForget {j : Fin (n + 2)} {i : Fin (n + 1)} (h : i.castSucc < j) :
    cubeConn S i.castSucc ≫ cubeForget S j = cubeForget S j.succ ≫ cubeConn S i :=
  cubeConn_cubeForget_of_contractNth_insertNth
    (Fin.contractNth_castSucc_castSucc_insertNth_succ _ h)

section Syntomic

variable {σ : Type*} [DecidableEq σ]

/-- Replace the entries `x = v a` and `y = v b` of a tuple by `x + y - x y` and `x + y`. -/
private def sumProdTuple {A : Type*} [CommRing A] (a b : σ) (v : σ → A) : σ → A :=
  Function.update (Function.update v a (v a + v b - v a * v b)) b (v a + v b)

private lemma map_sumProdTuple {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (a b k : σ)
    (v : σ → A) : f (sumProdTuple a b v k) = sumProdTuple a b (fun l ↦ f (v l)) k := by
  simp only [sumProdTuple, Function.update_apply]
  split_ifs <;> simp

open Polynomial in
/-- The substitution of `x + y - x y` and `x + y` for two variables `x` and `y` of a polynomial
ring adjoins a root `x` of the monic polynomial `X² - w X + (w - z)` with coefficients
`z = x + y - x y` and `w = x + y`. -/
private lemma exists_adjoinRoot_ringEquiv_sumProdTuple (R : Type*) [CommRing R] {a b : σ}
    (hab : a ≠ b) :
    ∃ q : (MvPolynomial σ R)[X], q.Monic ∧ ∃ e : AdjoinRoot q ≃+* MvPolynomial σ R,
      (e : AdjoinRoot q →+* MvPolynomial σ R).comp (algebraMap (MvPolynomial σ R) _) =
        (MvPolynomial.aeval (R := R) (sumProdTuple a b (MvPolynomial.X (R := R)))).toRingHom := by
  let v := sumProdTuple a b (MvPolynomial.X (R := R))
  let ψ : MvPolynomial σ R →+* MvPolynomial σ R := (MvPolynomial.aeval (R := R) v).toRingHom
  let q : (MvPolynomial σ R)[X] :=
    X ^ 2 - C (MvPolynomial.X b) * X + C (MvPolynomial.X b - MvPolynomial.X a)
  have hr : AdjoinRoot.root q ^ 2 - AdjoinRoot.of q (.X b) * AdjoinRoot.root q +
      (AdjoinRoot.of q (.X b) - AdjoinRoot.of q (.X a)) = 0 := by
    simpa [q] using AdjoinRoot.eval₂_root q
  have hψ (k) : ψ (.X k) = v k := by simp [ψ]
  have hψC (r) : ψ (.C r) = .C r := by simp [ψ, MvPolynomial.algebraMap_eq]
  have ha : v a = .X a + .X b - .X a * .X b := by simp [v, sumProdTuple, hab]
  have hb : v b = .X a + .X b := by simp [v, sumProdTuple]
  have hk (k) (h : k ≠ a) (h' : k ≠ b) : v k = .X k := by simp [v, sumProdTuple, h, h']
  -- The two maps send the root to `x`, and `y` to `w` minus the root.
  let f : AdjoinRoot q →+* MvPolynomial σ R := AdjoinRoot.lift ψ (.X a) <| by
    simp only [q, eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, map_sub, hψ, ha,
      hb]
    ring
  let g : MvPolynomial σ R →+* AdjoinRoot q := MvPolynomial.eval₂Hom
    ((AdjoinRoot.of q).comp MvPolynomial.C)
    (Function.update (Function.update (fun k ↦ AdjoinRoot.of q (.X k)) a (AdjoinRoot.root q)) b
      (AdjoinRoot.of q (.X b) - AdjoinRoot.root q))
  have ga : g (.X a) = AdjoinRoot.root q := by simp [g, hab]
  have gb : g (.X b) = AdjoinRoot.of q (.X b) - AdjoinRoot.root q := by simp [g]
  have gk (k) (h : k ≠ a) (h' : k ≠ b) : g (.X k) = AdjoinRoot.of q (.X k) := by simp [g, h, h']
  have gC (r) : g (.C r) = AdjoinRoot.of q (.C r) := by simp [g]
  have fof (x) : f (AdjoinRoot.of q x) = ψ x := AdjoinRoot.lift_of _
  have froot : f (AdjoinRoot.root q) = .X a := AdjoinRoot.lift_root _
  refine ⟨q, by simp only [q]; monicity!, .ofRingHom f g ?_ ?_, RingHom.ext fof⟩
  · refine MvPolynomial.ringHom_ext (fun r ↦ by simp [gC, fof, hψC]) fun k ↦ ?_
    by_cases h : k = a
    · simp [h, ga, froot]
    by_cases h' : k = b
    · simp [h', gb, froot, fof, hψ, hb]
    · simp [gk, fof, hψ, h, h', hk]
  · refine AdjoinRoot.ringHom_ext (MvPolynomial.ringHom_ext
      (fun r ↦ by simp [gC, fof, hψC]) fun k ↦ ?_) (by simp [ga, froot])
    by_cases h : k = a
    · subst h
      simp only [RingHom.comp_apply, fof, hψ, ha, map_sub, map_add, map_mul, ga, gb,
        RingHom.id_apply]
      linear_combination hr
    by_cases h' : k = b
    · simp [h', ga, gb, fof, hψ, hb]
    · simp [gk, fof, hψ, h, h', hk]

/-- The endomorphism of an affine space replacing two coordinates `x` and `y` by `x + y - x y` and
`x + y`. -/
private def sumProdMap {σ : Type u} [DecidableEq σ] (S : Scheme.{u}) (a b : σ) :
    𝔸(σ; S) ⟶ 𝔸(σ; S) :=
  homOfVector (𝔸(σ; S) ↘ S) (sumProdTuple a b (coord S))

/-- The maps `sumProdMap` are compatible with change of base. -/
private lemma isPullback_map_sumProdMap {σ : Type u} [DecidableEq σ] (a b : σ) (f : S ⟶ T) :
    IsPullback (map σ f) (sumProdMap S a b) (sumProdMap T a b) (map σ f) := by
  refine .of_bot ?_ ?_ (isPullback_map f)
  · simpa only [sumProdMap, homOfVector_over] using isPullback_map f
  · apply hom_ext (by simp [sumProdMap])
    intro k
    simp only [sumProdMap, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      homOfVector_appTop_coord, map_appTop_coord]
    exact (map_sumProdTuple _ _ _ _ _).trans (by simp only [map_appTop_coord])

/-- The map of affine spaces replacing `x` and `y` by `x + y - x y` and `x + y` is finite, and
syntomic of relative dimension zero: `x` is a root of a monic polynomial over the target. -/
private lemma sumProdMap_spec {σ : Type u} [DecidableEq σ] (S : Scheme.{u}) {a b : σ}
    (hab : a ≠ b) :
    TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 0 (sumProdMap S a b) ∧
      IsFinite (sumProdMap S a b) := by
  -- By base change it suffices to treat the spectrum of a ring.
  suffices h : ∀ (R : Type u) [CommRing R],
      TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 0 (sumProdMap (Spec (.of R)) a b) ∧
        IsFinite (sumProdMap (Spec (.of R)) a b) from
    have H := isPullback_map_sumProdMap a b (specULiftZIsTerminal.from S)
    ⟨MorphismProperty.of_isPullback H (h _).1, MorphismProperty.of_isPullback H (h _).2⟩
  intro R _
  obtain ⟨q, hq, e, he⟩ := exists_adjoinRoot_ringEquiv_sumProdTuple R hab
  have hS : sumProdMap (Spec (.of R)) a b = (SpecIso σ (.of R)).hom ≫
      Spec.map (CommRingCat.ofHom ((e : AdjoinRoot q →+* MvPolynomial σ R).comp
        (algebraMap (MvPolynomial σ R) _))) ≫ (SpecIso σ (.of R)).inv := by
    rw [← Iso.inv_comp_eq, he, ← homOfAlgebra_def]
    apply hom_ext
    · rw [homOfAlgebra_over, Category.assoc, sumProdMap, homOfVector_over, SpecIso_inv_over,
        MvPolynomial.algebraMap_eq]
    · intro k
      rw [homOfAlgebra_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sumProdMap,
        homOfVector_appTop_coord]
      refine (map_sumProdTuple (SpecIso σ (.of R)).inv.appTop.hom a b k _).trans ?_
      refine Eq.trans ?_ (map_sumProdTuple (Scheme.ΓSpecIso _).inv.hom a b k _).symm
      exact congr(sumProdTuple a b $(funext fun l ↦ SpecIso_inv_appTop_coord (.of R) l) k)
  have hs := TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.adjoinRoot_of_monic hq
  have := hq.finite_adjoinRoot
  constructor
  · rw [hS, MorphismProperty.cancel_left_of_respectsIso
      (@TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 0),
      MorphismProperty.cancel_right_of_respectsIso
      (@TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 0),
      TauCeti.AlgebraicGeometry.syntomicOfRelativeDimension_SpecMap_iff]
    exact RingHom.locally_of (TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso 0) _
      ((TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso 0).1 _ e
        (TauCeti.isStandardSyntomicOfRelativeDimension_algebraMap.mpr hs))
  · have : IsFinite (Spec.map (CommRingCat.ofHom ((e : AdjoinRoot q →+* MvPolynomial σ R).comp
        (algebraMap (MvPolynomial σ R) _)))) :=
      (IsFinite.SpecMap_iff _).mpr
        ((RingHom.Finite.of_surjective _ e.surjective).comp (RingHom.finite_algebraMap.mpr this))
    rw [hS]
    infer_instance

/-- A connection map is a finite map followed by a coordinate projection. -/
private lemma sumProdMap_cubeForget (i : Fin (n + 1)) :
    sumProdMap S (ULift.up i.castSucc) (ULift.up i.succ) ≫ cubeForget S i.succ = cubeConn S i := by
  apply hom_ext (by simp [sumProdMap])
  rintro ⟨k⟩
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeForget_appTop_coord, sumProdMap,
    homOfVector_appTop_coord, sumProdTuple, Function.update_of_ne (by simp)]
  by_cases h : k = i
  · subst h
    simp [Fin.succAbove_succ_self]
  · rw [Function.update_of_ne, cubeConn_appTop_coord_of_ne h]
    rw [Ne, ULift.up_inj, ← Fin.succAbove_succ_self i]
    exact fun hk ↦ h (Fin.succAbove_right_injective hk)

/-- The connection maps of cubes are syntomic of relative dimension one: flat, locally of finite
presentation, and with fibres that are local complete intersections of pure dimension one. The fibre
over `z` is the curve `(1 - x) (1 - y) = 1 - z`, for `z = 1` a pair of crossing lines. -/
instance (i : Fin (n + 1)) :
    TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 (cubeConn S i) := by
  have := (sumProdMap_spec S (a := ULift.up.{u} i.castSucc) (b := ULift.up i.succ)
    (by simpa using i.castSucc_lt_succ.ne)).1
  simpa only [zero_add, sumProdMap_cubeForget] using
    TauCeti.AlgebraicGeometry.syntomicOfRelativeDimension_comp 0
      (sumProdMap S (ULift.up i.castSucc) (ULift.up i.succ)) (cubeForget S i.succ)

/-- Over a locally Noetherian base, the generic point `y` of an irreducible component of a fibre of
a connection map `μ` satisfies `dim {y}⁻ = dim {μ y}⁻ + 1`. -/
theorem height_eq_height_cubeConn_add_one [IsLocallyNoetherian S] (i : Fin (n + 1))
    {y : 𝔸(ULift.{u} (Fin (n + 2)); S)} (hy : (cubeConn S i).IsFiberGenericPoint y) :
    Order.height y = Order.height (cubeConn S i y) + 1 := by
  obtain ⟨hs, hf⟩ :=
    sumProdMap_spec S (a := ULift.up.{u} i.castSucc) (b := ULift.up i.succ)
      (by simpa using i.castSucc_lt_succ.ne)
  have := hs.flat
  rw [← sumProdMap_cubeForget] at hy
  rw [← sumProdMap_cubeForget, Scheme.Hom.comp_apply,
    ← height_eq_height_cubeForget_add_one i.succ (hy.of_comp_of_generalizingMap
      (Flat.generalizingMap _))]
  -- The finite map preserves the dimensions of the closures of points.
  exact le_antisymm (Order.height_le_height_apply_of_strictMono _ (Scheme.Hom.strictMono _) y)
    ((Scheme.Hom.isClosedMap _).specializingMap.height_apply_le_height y)

end Syntomic

end AlgebraicGeometry.AffineSpace
