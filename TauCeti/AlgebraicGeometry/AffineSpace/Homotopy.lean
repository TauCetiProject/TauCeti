/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AffineSpace.Simplex
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.Algebra.Order.BigOperators.Group.LocallyFinite
import TauCeti.AlgebraicGeometry.AffineSpace.Basic
import TauCeti.AlgebraicGeometry.Fibers.Dimension.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.RationalPoint.Basic
import TauCeti.Data.Fin.Basic

/-!
# Algebraic homotopies of cubes and simplices

An algebraic homotopy is a morphism `g : 𝔸¹_S ⟶ T`, from `g₀` to `g₁`, its restrictions to the
sections `0` and `1`. It induces a morphism `𝔸ⁿ⁺¹_S ⟶ 𝔸ⁿ_T` of cubes, whose source has the homotopy
parameter as its first coordinate (`AlgebraicGeometry.AffineSpace.cubeHomotopy`). Its restrictions
to the faces at `0` and `1` in the first coordinate are the maps of cubes induced by `g₀` and `g₁`,
and it is compatible with the faces in the other coordinates. It is a base change of `g`, so it is
flat if `g` is.

Two morphisms `f` and `g` to an affine space are joined by the straight-line homotopy
`(1 - s) f + s g` (`AlgebraicGeometry.AffineSpace.lineHomotopy`), and the maps of algebraic
simplices carry straight-line homotopies to straight-line homotopies. We use two of them, in
barycentric coordinates `t_i`.

* `AlgebraicGeometry.AffineSpace.mergeHomotopy` moves the vertex `0` of the `(n + 1)`-simplex to the
  vertex `1`. It goes from the identity to the projection merging these vertices followed by the
  inclusion of the face opposite to `0`, and is given by
  `(s, t) ↦ ((1 - s) t₀, t₁ + s t₀, t₂, …)`. On affine coordinates it is a connection map of cubes,
  so it is flat with fibres of pure dimension one.
* `AlgebraicGeometry.AffineSpace.faceHomotopy` moves the face of the `(n + 1)`-simplex opposite to
  the vertex `1` to the face opposite to the vertex `0`, and is given by
  `(s, t) ↦ ((1 - s) t₀, s t₀, t₁, …)`. It contracts the lines over the points with `t₀ = 0`, and is
  injective elsewhere.

The homotopy `mergeHomotopy` is constant on the faces of the simplex which do not contain the vertex
`0`, and on the other ones it factors through `faceHomotopy`.

## Main declarations

* `AlgebraicGeometry.AffineSpace.cubeHomotopy`: the morphism of cubes given by a homotopy, and
  `AlgebraicGeometry.AffineSpace.isPullback_cubeHomotopy`, which exhibits it as a base change;
* `AlgebraicGeometry.AffineSpace.lineHomotopy`: straight-line homotopies;
* `AlgebraicGeometry.AffineSpace.mergeHomotopy`, `AlgebraicGeometry.AffineSpace.faceHomotopy`: the
  two homotopies of simplices above;
* `AlgebraicGeometry.AffineSpace.map_simplexMap_mergeHomotopy_of_ne`,
  `AlgebraicGeometry.AffineSpace.map_simplexMap_mergeHomotopy_of_eq`: the restrictions of
  `mergeHomotopy` to the faces of the simplex;
* `AlgebraicGeometry.AffineSpace.height_eq_height_cubeHomotopy_mergeHomotopy_add_one`,
  `AlgebraicGeometry.AffineSpace.height_le_height_cubeHomotopy_faceHomotopy_or`: the effect of
  `mergeHomotopy` and `faceHomotopy` on the dimensions of closures of points.

## References

* M. Levine, *Bloch's higher Chow groups revisited*, Astérisque 226 (1994), 235–320.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.AffineSpace

universe u

variable {S T T' X Y : Scheme.{u}} {l m n : ℕ}

/-! ### Homotopies as maps of cubes -/

/-- The morphism of cubes `𝔸ⁿ⁺¹_S ⟶ 𝔸ⁿ_T` given by a homotopy `g : 𝔸¹_S ⟶ T`: the first coordinate
is the homotopy parameter, and the other ones are the coordinates of the target. -/
def cubeHomotopy (n : ℕ) (g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T) :
    𝔸(ULift.{u} (Fin (n + 1)); S) ⟶ 𝔸(ULift.{u} (Fin n); T) :=
  homOfVector (reindex (fun _ ↦ ULift.up 0) S ≫ g) fun j ↦ coord S (ULift.up j.down.succ)

/-- Over the base, the morphism of cubes is the homotopy, applied to the first coordinate. -/
@[reassoc (attr := simp)]
lemma cubeHomotopy_over (g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T) :
    cubeHomotopy n g ≫ 𝔸(ULift.{u} (Fin n); T) ↘ T = reindex (fun _ ↦ ULift.up 0) S ≫ g :=
  homOfVector_over _ _

/-- The coordinates pull back to the coordinates other than the first one. -/
@[simp]
lemma cubeHomotopy_appTop_coord (g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T) (j : ULift.{u} (Fin n)) :
    (cubeHomotopy n g).appTop (coord T j) = coord S (ULift.up j.down.succ) :=
  homOfVector_appTop_coord _ _ _

instance (B : Scheme.{u}) [S.Over B] [T.Over B] (g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T) [g.IsOver B] :
    (cubeHomotopy n g).IsOver B where
  comp_over := by
    rw [← comp_over (𝔸(ULift.{u} (Fin n); T) ↘ T) B, cubeHomotopy_over_assoc, comp_over,
      ← comp_over (𝔸(ULift.{u} (Fin 1); S) ↘ S) B, reindex_over_assoc, comp_over]

/-- A homotopy followed by a morphism of bases. -/
@[reassoc]
lemma cubeHomotopy_map (g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T) (h : T ⟶ T') :
    cubeHomotopy n g ≫ map (ULift.{u} (Fin n)) h = cubeHomotopy n (g ≫ h) :=
  hom_ext (by simp) fun j ↦ by
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord,
      cubeHomotopy_appTop_coord]

/-- A morphism of bases followed by a homotopy. -/
@[reassoc]
lemma map_cubeHomotopy {S' : Scheme.{u}} (h : S' ⟶ S) (g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T) :
    map (ULift.{u} (Fin (n + 1))) h ≫ cubeHomotopy n g =
      cubeHomotopy n (map (ULift.{u} (Fin 1)) h ≫ g) :=
  hom_ext (by simp only [Category.assoc, cubeHomotopy_over, map_reindex_assoc]) fun j ↦ by
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord,
      cubeHomotopy_appTop_coord]

/-- A constant homotopy gives the projection forgetting the homotopy parameter, followed by the map
induced on cubes. -/
lemma cubeHomotopy_over_comp (f : S ⟶ T) :
    cubeHomotopy n (𝔸(ULift.{u} (Fin 1); S) ↘ S ≫ f) =
      cubeForget S 0 ≫ map (ULift.{u} (Fin n)) f :=
  hom_ext (by simp) fun j ↦ by
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord,
      cubeHomotopy_appTop_coord, cubeForget_appTop_coord, Fin.succAbove_zero]

/-- The restriction to a face in the first coordinate is induced by the restriction of the homotopy
to the corresponding section of the affine line. -/
@[reassoc (attr := simp)]
lemma cubeFace_zero_cubeHomotopy (a : Γ(S, ⊤)) (g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T) :
    cubeFace S 0 a ≫ cubeHomotopy n g =
      map (ULift.{u} (Fin n)) (homOfVector (𝟙 S) (fun _ ↦ a) ≫ g) := by
  refine hom_ext ?_ fun j ↦ ?_
  · rw [Category.assoc, cubeHomotopy_over, map_over, ← Category.assoc, ← Category.assoc]
    congr 1
    refine hom_ext (by simp) fun j ↦ ?_
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
      homOfVector_appTop_coord, cubeFace_appTop_coord_self]
  · have := cubeFace_appTop_coord_succAbove (S := S) 0 a j.down
    rw [Fin.succAbove_zero] at this
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_appTop_coord,
      cubeHomotopy_appTop_coord, this]

/-- The faces in the coordinates other than the first one commute with the morphism given by a
homotopy `g`, if `g` is constant on the function defining the face. This applies to the faces at `0`
and `1` and to every homotopy. -/
@[reassoc]
lemma cubeFace_succ_cubeHomotopy (i : Fin (n + 1)) {a : Γ(S, ⊤)} {b : Γ(T, ⊤)}
    {g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T}
    (h : g.appTop b = (𝔸(ULift.{u} (Fin 1); S) ↘ S).appTop a) :
    cubeFace S i.succ a ≫ cubeHomotopy (n + 1) g = cubeHomotopy n g ≫ cubeFace T i b := by
  have hr : cubeFace S i.succ a ≫ reindex (fun _ : ULift.{u} (Fin 1) ↦ ULift.up 0) S =
      reindex (fun _ ↦ ULift.up 0) S := by
    refine hom_ext (by simp) fun j ↦ ?_
    have := cubeFace_appTop_coord_succAbove i.succ a 0
    rw [Fin.succ_succAbove_zero] at this
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord, this]
  refine hom_ext (by simp [reassoc_of% hr]) ?_
  rintro ⟨j⟩
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
  · rw [comp_cubeFace_appTop_coord, Fin.insertNth_apply_same, cubeHomotopy_over,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeHomotopy_appTop_coord,
      cubeFace_appTop_coord_self, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, reindex_over]
  · have := cubeFace_appTop_coord_succAbove i.succ a j.succ
    rw [Fin.succ_succAbove_succ] at this
    rw [comp_cubeFace_appTop_coord, Fin.insertNth_apply_succAbove, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, cubeHomotopy_appTop_coord, cubeHomotopy_appTop_coord, this]

/-- Functions from the base pull back along the homotopy to functions of the first coordinate. -/
@[simp]
lemma cubeHomotopy_appTop_over_appTop (g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T) (b : Γ(T, ⊤)) :
    (cubeHomotopy n g).appTop ((𝔸(ULift.{u} (Fin n); T) ↘ T).appTop b) =
      (reindex (fun _ : ULift.{u} (Fin 1) ↦ ULift.up (0 : Fin (n + 1))) S).appTop
        (g.appTop b) := by
  simp only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, cubeHomotopy_over]

/-- If the homotopy leaves a function on the base constant, then the equation of a face given by
this function pulls back to the equation of the corresponding face in the next coordinate. -/
lemma cubeHomotopy_appTop_cubeFaceEquation (i : Fin (n + 1)) {a : Γ(S, ⊤)} {b : Γ(T, ⊤)}
    {g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T}
    (h : g.appTop b = (𝔸(ULift.{u} (Fin 1); S) ↘ S).appTop a) :
    (cubeHomotopy (n + 1) g).appTop (cubeFaceEquation T i b) = cubeFaceEquation S i.succ a := by
  rw [cubeFaceEquation_def, cubeFaceEquation_def, map_sub, cubeHomotopy_appTop_coord,
    cubeHomotopy_appTop_over_appTop, h, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    reindex_over]

/-- The morphism of cubes given by a homotopy is a base change of the homotopy. -/
lemma isPullback_cubeHomotopy (n : ℕ) (g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T) :
    IsPullback (cubeHomotopy n g) (reindex (fun _ ↦ ULift.up 0) S)
      (𝔸(ULift.{u} (Fin n); T) ↘ T) g := by
  let e := (isPullback_cubeForget (S := S) (n := n) 0).isoIsPullback _ _
    (isPullback_map (n := ULift.{u} (Fin n)) (𝔸(ULift.{u} (Fin 1); S) ↘ S))
  have he : cubeHomotopy n g = e.hom ≫ map (ULift.{u} (Fin n)) g := by
    refine hom_ext (by simp [e]) fun j ↦ ?_
    have h : e.hom.appTop (coord 𝔸(ULift.{u} (Fin 1); S) j) =
        coord S (ULift.up (Fin.succAbove 0 j.down)) := by
      rw [← map_appTop_coord (𝔸(ULift.{u} (Fin 1); S) ↘ S), ← CommRingCat.comp_apply,
        ← Scheme.Hom.comp_appTop, IsPullback.isoIsPullback_hom_fst, cubeForget_appTop_coord]
    rw [cubeHomotopy_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      map_appTop_coord, h, Fin.succAbove_zero]
  have H : IsPullback e.hom (reindex (fun _ ↦ ULift.up 0) S)
      (𝔸(ULift.{u} (Fin n); 𝔸(ULift.{u} (Fin 1); S)) ↘ 𝔸(ULift.{u} (Fin 1); S)) (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [Category.comp_id]; exact IsPullback.isoIsPullback_hom_snd ..⟩
  simpa only [he, Category.id_comp] using H.paste_horiz (isPullback_map g)

/-- The morphism of cubes given by a flat homotopy is flat. -/
instance (g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T) [Flat g] : Flat (cubeHomotopy n g) :=
  MorphismProperty.of_isPullback (isPullback_cubeHomotopy n g).flip inferInstance

/-- The morphism of cubes given by a homotopy of pure relative dimension `d` has pure relative
dimension `d`. -/
instance (d : ℕ) (g : 𝔸(ULift.{u} (Fin 1); S) ⟶ T) [LocallyOfFiniteType g]
    [TauCeti.AlgebraicGeometry.PureRelativeDimension d g] :
    TauCeti.AlgebraicGeometry.PureRelativeDimension d (cubeHomotopy n g) :=
  .of_isPullback (isPullback_cubeHomotopy n g).flip

/-! ### Straight-line homotopies -/

/-- The **straight-line homotopy** `(1 - s) f + s g` between two morphisms `f` and `g` to an affine
space, where `s` is the coordinate of the affine line over their source. It lies over the same
morphism to the base as `f`. -/
def lineHomotopy {σ : Type u} (f g : X ⟶ 𝔸(σ; S)) : 𝔸(ULift.{u} (Fin 1); X) ⟶ 𝔸(σ; S) :=
  homOfVector (𝔸(ULift.{u} (Fin 1); X) ↘ X ≫ f ≫ 𝔸(σ; S) ↘ S) fun j ↦
    (1 - coord X (ULift.up 0)) * (𝔸(ULift.{u} (Fin 1); X) ↘ X).appTop (f.appTop (coord S j)) +
      coord X (ULift.up 0) * (𝔸(ULift.{u} (Fin 1); X) ↘ X).appTop (g.appTop (coord S j))

section lineHomotopy

variable {σ : Type u} (f g : X ⟶ 𝔸(σ; S))

/-- The straight-line homotopy lies over the same morphism to the base as `f`. -/
@[reassoc (attr := simp)]
lemma lineHomotopy_over :
    lineHomotopy f g ≫ 𝔸(σ; S) ↘ S = 𝔸(ULift.{u} (Fin 1); X) ↘ X ≫ f ≫ 𝔸(σ; S) ↘ S :=
  homOfVector_over _ _

/-- The coordinates pull back along the straight-line homotopy to `(1 - s) f + s g`. -/
@[simp]
lemma lineHomotopy_appTop_coord (j : σ) : (lineHomotopy f g).appTop (coord S j) =
    (1 - coord X (ULift.up 0)) * (𝔸(ULift.{u} (Fin 1); X) ↘ X).appTop (f.appTop (coord S j)) +
      coord X (ULift.up 0) * (𝔸(ULift.{u} (Fin 1); X) ↘ X).appTop (g.appTop (coord S j)) :=
  homOfVector_appTop_coord _ _ _

/-- The straight-line homotopy from a morphism to itself is constant. -/
@[simp]
lemma lineHomotopy_self : lineHomotopy f f = 𝔸(ULift.{u} (Fin 1); X) ↘ X ≫ f :=
  hom_ext (by simp) fun j ↦ by
    rw [lineHomotopy_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    ring

/-- The straight-line homotopies are natural in the source. -/
@[reassoc]
lemma map_lineHomotopy (h : Y ⟶ X) :
    map (ULift.{u} (Fin 1)) h ≫ lineHomotopy f g = lineHomotopy (h ≫ f) (h ≫ g) := by
  refine hom_ext (by simp) fun j ↦ ?_
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, lineHomotopy_appTop_coord, map_add,
    map_mul, map_sub, map_one, map_appTop_coord, map_appTop_over_appTop]

/-- The straight-line homotopy starts at `f`. -/
@[reassoc (attr := simp)]
lemma homOfVector_zero_lineHomotopy :
    homOfVector (𝟙 X) (fun _ ↦ 0) ≫ lineHomotopy f g = f := by
  refine hom_ext (by simp) fun j ↦ ?_
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, lineHomotopy_appTop_coord, map_add,
    map_mul, map_sub, map_one, homOfVector_appTop_coord, homOfVector_appTop_over_appTop,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]
  ring

variable {f g} in
/-- The straight-line homotopy ends at `g`, if `f` and `g` lie over the same morphism to the
base. -/
@[reassoc]
lemma homOfVector_one_lineHomotopy (h : f ≫ 𝔸(σ; S) ↘ S = g ≫ 𝔸(σ; S) ↘ S) :
    homOfVector (𝟙 X) (fun _ ↦ 1) ≫ lineHomotopy f g = g := by
  refine hom_ext (by simp [h]) fun j ↦ ?_
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, lineHomotopy_appTop_coord, map_add,
    map_mul, map_sub, map_one, homOfVector_appTop_coord, homOfVector_appTop_over_appTop,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]
  ring

instance (B : Scheme.{u}) [S.Over B] [X.Over B] [f.IsOver B] : (lineHomotopy f g).IsOver B where
  comp_over := by
    rw [← comp_over (𝔸(σ; S) ↘ S) B, lineHomotopy_over_assoc, comp_over, comp_over, comp_over]

end lineHomotopy

/-- The barycentric coordinates of a simplex pull back along a straight-line homotopy to
`(1 - s) f + s g`. -/
@[simp]
lemma lineHomotopy_appTop_simplexCoord (f g : X ⟶ 𝔸(ULift.{u} (Fin n); S)) (i : Fin (n + 1)) :
    (lineHomotopy f g).appTop (simplexCoord S n i) =
      (1 - coord X (ULift.up 0)) *
          (𝔸(ULift.{u} (Fin 1); X) ↘ X).appTop (f.appTop (simplexCoord S n i)) +
        coord X (ULift.up 0) *
          (𝔸(ULift.{u} (Fin 1); X) ↘ X).appTop (g.appTop (simplexCoord S n i)) := by
  refine congrFun (TauCeti.eq_of_forall_sum_Ici_eq
    (f := fun i ↦ (lineHomotopy f g).appTop (simplexCoord S n i))
    (g := fun i ↦ (1 - coord X (ULift.up 0)) *
        (𝔸(ULift.{u} (Fin 1); X) ↘ X).appTop (f.appTop (simplexCoord S n i)) +
      coord X (ULift.up 0) *
        (𝔸(ULift.{u} (Fin 1); X) ↘ X).appTop (g.appTop (simplexCoord S n i))) fun j ↦ ?_) i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, sum_Ici_simplexCoord]
  cases j using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, map_one]
    ring
  | succ k => simp only [Fin.cons_succ, lineHomotopy_appTop_coord]

/-- A map of simplices is affine, so it carries straight-line homotopies to straight-line
homotopies. -/
@[reassoc]
lemma lineHomotopy_simplexMap (f g : X ⟶ 𝔸(ULift.{u} (Fin m); S)) (χ : Fin (m + 1) → Fin (n + 1)) :
    lineHomotopy f g ≫ simplexMap S χ = lineHomotopy (f ≫ simplexMap S χ) (g ≫ simplexMap S χ) :=
  simplex_hom_ext (by simp) fun i ↦ by
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, lineHomotopy_appTop_simplexCoord,
      simplexMap_appTop_simplexCoord, map_sum, Finset.sum_add_distrib, Finset.mul_sum]

/-! ### Merging the first two vertices of a simplex -/

/-- The homotopy of the algebraic `(n + 1)`-simplex moving the vertex `0` to the vertex `1`: the
straight-line homotopy from the identity to the projection merging the two vertices followed by the
inclusion of the face opposite to `0`. -/
def mergeHomotopy (S : Scheme.{u}) (n : ℕ) :
    𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (n + 1)); S)) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); S) :=
  lineHomotopy (𝟙 _) (cubeForget S 0 ≫ simplexMap S (Fin.succAbove 0))

/-- The homotopy moving the vertex `0` to the vertex `1` is a straight-line homotopy. -/
lemma mergeHomotopy_def (S : Scheme.{u}) (n : ℕ) : mergeHomotopy S n =
    lineHomotopy (𝟙 _) (cubeForget S 0 ≫ simplexMap S (Fin.succAbove 0)) :=
  (rfl)

instance (B : Scheme.{u}) [S.Over B] : (mergeHomotopy S n).IsOver B := by
  unfold mergeHomotopy
  infer_instance

/-- The homotopy starts at the identity. -/
@[reassoc (attr := simp)]
lemma homOfVector_zero_mergeHomotopy :
    homOfVector (𝟙 _) (fun _ ↦ 0) ≫ mergeHomotopy S n = 𝟙 _ :=
  homOfVector_zero_lineHomotopy _ _

/-- The homotopy ends at the projection merging the vertices `0` and `1`, followed by the inclusion
of the face opposite to `0`. -/
@[reassoc (attr := simp)]
lemma homOfVector_one_mergeHomotopy :
    homOfVector (𝟙 _) (fun _ ↦ 1) ≫ mergeHomotopy S n =
      cubeForget S 0 ≫ simplexMap S (Fin.succAbove 0) :=
  homOfVector_one_lineHomotopy (by simp)

/-- The barycentric coordinate `t₀` pulls back to `(1 - s) t₀`. -/
@[simp]
lemma mergeHomotopy_appTop_simplexCoord_zero :
    (mergeHomotopy S n).appTop (simplexCoord S (n + 1) 0) =
      (1 - coord _ (ULift.up 0)) * mixedSimplexCoord (ULift.{u} (Fin 1)) S (n + 1) 0 := by
  rw [mergeHomotopy, lineHomotopy_appTop_simplexCoord, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, simplexMap_appTop_simplexCoord, mixedSimplexCoord_def]
  simp

/-- The barycentric coordinate `t₁` pulls back to `t₁ + s t₀`. -/
@[simp]
lemma mergeHomotopy_appTop_simplexCoord_one :
    (mergeHomotopy S n).appTop (simplexCoord S (n + 1) 1) =
      mixedSimplexCoord (ULift.{u} (Fin 1)) S (n + 1) 1 +
        coord _ (ULift.up 0) * mixedSimplexCoord (ULift.{u} (Fin 1)) S (n + 1) 0 := by
  have h : ({l | Fin.predAbove 0 l = 0} : Finset (Fin (n + 2))) = {0, 1} := by
    ext l
    cases l using Fin.cases <;> simp [Fin.succ_eq_one_iff]
  rw [mergeHomotopy, lineHomotopy_appTop_simplexCoord, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply,
    simplexMap_appTop_simplexCoord_of_iff (j := 0) fun l ↦ by simp [Fin.succ_eq_one_iff],
    ← simplexMap_predAbove, simplexMap_appTop_simplexCoord, h, Finset.sum_pair zero_ne_one,
    mixedSimplexCoord_def, mixedSimplexCoord_def, map_add, Scheme.Hom.id_appTop,
    CommRingCat.id_apply]
  ring

/-- The barycentric coordinates `t₂, t₃, …` are constant along the homotopy. -/
@[simp]
lemma mergeHomotopy_appTop_simplexCoord_succ_succ (i : Fin n) :
    (mergeHomotopy S n).appTop (simplexCoord S (n + 1) i.succ.succ) =
      mixedSimplexCoord (ULift.{u} (Fin 1)) S (n + 1) i.succ.succ := by
  rw [mergeHomotopy, lineHomotopy_appTop_simplexCoord, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, simplexMap_appTop_simplexCoord_of_iff (j := i.succ) fun l ↦ by simp,
    ← simplexMap_predAbove, simplexMap_appTop_simplexCoord_of_iff (j := i.succ.succ) fun l ↦ by
      cases l using Fin.cases <;> simp [(Fin.succ_ne_zero _).symm],
    mixedSimplexCoord_def, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  ring

/-- The equation of the face opposite to the vertex `0` pulls back along the homotopy of cubes given
by `AlgebraicGeometry.AffineSpace.mergeHomotopy` to minus the product of `s - 1`, for `s` the
homotopy parameter, and of the equation itself. -/
@[simp]
lemma cubeHomotopy_mergeHomotopy_appTop_mixedSimplexCoord_zero :
    (cubeHomotopy m (mergeHomotopy S n)).appTop (mixedSimplexCoord _ S (n + 1) 0) =
      -(cubeFaceEquation _ 0 1 * mixedSimplexCoord _ S (n + 1) 0) := by
  rw [mixedSimplexCoord_def, cubeHomotopy_appTop_over_appTop,
    mergeHomotopy_appTop_simplexCoord_zero, mixedSimplexCoord_def, mixedSimplexCoord_def,
    map_mul, map_sub, map_one, reindex_appTop_coord,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, reindex_over, cubeFaceEquation_def, map_one]
  ring

/-- In the affine coordinates, moving the vertex `0` to the vertex `1` replaces `x₁ = 1 - t₀` by
`s + x₁ - s x₁`, and leaves the other coordinates unchanged. So the homotopy is a connection map of
cubes, up to an isomorphism. -/
private lemma exists_iso_comp_cubeConn_eq_mergeHomotopy (S : Scheme.{u}) (n : ℕ) :
    ∃ e : 𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (n + 1)); S)) ≅ 𝔸(ULift.{u} (Fin (n + 2)); S),
      e.hom ≫ cubeConn S 0 = mergeHomotopy S n := by
  let e := (isPullback_map (n := ULift.{u} (Fin 1))
    (𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S)).flip.isoIsPullback _ _ (isPullback_cubeForget (S := S) 0)
  have h₁ : e.hom ≫ cubeForget S 0 = 𝔸(ULift.{u} (Fin 1); _) ↘ _ :=
    IsPullback.isoIsPullback_hom_fst ..
  have h₂ : e.hom ≫ reindex (fun _ ↦ ULift.up 0) S = map _ (𝔸(ULift.{u} (Fin (n + 1)); S) ↘ S) :=
    IsPullback.isoIsPullback_hom_snd ..
  have hs : e.hom.appTop (coord S (ULift.up 0)) = coord _ (ULift.up 0) := by
    have := congr(($h₂).appTop (coord S (ULift.up 0)))
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_appTop_coord,
      map_appTop_coord] using this
  have hc (k : Fin (n + 1)) : e.hom.appTop (coord S (ULift.up k.succ)) =
      (𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin (n + 1)); S)) ↘ _).appTop (coord S (ULift.up k)) := by
    have := congr(($h₁).appTop (coord S (ULift.up k)))
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeForget_appTop_coord,
      Fin.succAbove_zero] using this
  refine ⟨e, hom_ext ?_ ?_⟩
  · rw [Category.assoc, comp_over, ← comp_over (cubeForget S 0) S, reassoc_of% h₁, mergeHomotopy,
      lineHomotopy_over, Category.id_comp]
  rintro ⟨k⟩
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, mergeHomotopy, lineHomotopy_appTop_coord,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, simplexMap_succAbove_zero]
  cases k using Fin.cases with
  | zero =>
    rw [cubeConn_appTop_coord_self, cubeFace_appTop_coord_self]
    simp only [map_add, map_mul, map_sub, Fin.castSucc_zero, hs, hc, map_one, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
    ring
  | succ k =>
    have hk := cubeFace_appTop_coord_succAbove (S := S) 0 1 k
    rw [Fin.succAbove_zero] at hk
    rw [cubeConn_appTop_coord_of_ne (Fin.succ_ne_zero k), hk, cubeForget_appTop_coord,
      Fin.succ_succAbove_succ, hc]
    simp only [Fin.succAbove_zero, Scheme.Hom.id_appTop, CommRingCat.id_apply]
    ring

/-- The homotopy moving the vertex `0` to the vertex `1` is syntomic of relative dimension one, in
particular flat with fibres of pure dimension one. -/
instance : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 (mergeHomotopy S n) := by
  obtain ⟨e, he⟩ := exists_iso_comp_cubeConn_eq_mergeHomotopy S n
  rw [← he]
  exact (MorphismProperty.cancel_left_of_respectsIso
    (@TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1) e.hom _).mpr inferInstance

/-- Over a locally Noetherian base, the generic point `y` of an irreducible component of a fibre of
the morphism of cubes `h` given by `AlgebraicGeometry.AffineSpace.mergeHomotopy` satisfies
`dim {y}⁻ = dim {h y}⁻ + 1`. -/
theorem height_eq_height_cubeHomotopy_mergeHomotopy_add_one [IsLocallyNoetherian S]
    {y : 𝔸(ULift.{u} (Fin (m + 1)); 𝔸(ULift.{u} (Fin (n + 1)); S))}
    (hy : (cubeHomotopy m (mergeHomotopy S n)).IsFiberGenericPoint y) :
    Order.height y = Order.height (cubeHomotopy m (mergeHomotopy S n) y) + 1 := by
  have : IsLocallyNoetherian 𝔸(ULift.{u} (Fin m); S) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin m); S) ↘ S)
  obtain ⟨e, he⟩ := exists_iso_comp_cubeConn_eq_mergeHomotopy S n
  -- Both the morphism and a connection map over `𝔸(ULift (Fin m); S)` are base changes of a
  -- connection map over `S`, so they agree up to the exchange of the two affine factors.
  let c := commIso (ULift.{u} (Fin m)) (ULift.{u} (Fin (n + 1))) S
  have H₁ : IsPullback (reindex (fun _ ↦ ULift.up 0) _ ≫ e.hom) (cubeHomotopy m (mergeHomotopy S n))
      (cubeConn S 0) (c.hom ≫ map _ (𝔸(ULift.{u} (Fin m); S) ↘ S)) := by
    have h : IsPullback e.hom (mergeHomotopy S n) (cubeConn S 0) (𝟙 _) :=
      .of_horiz_isIso ⟨by rw [he, Category.comp_id]⟩
    simpa only [c, commIso_hom_map_over, Category.comp_id] using
      (isPullback_cubeHomotopy m (mergeHomotopy S n)).flip.paste_horiz h
  have H₂ := isPullback_map_cubeConn (0 : Fin (n + 1)) (𝔸(ULift.{u} (Fin m); S) ↘ S)
  obtain ⟨l, H⟩ : ∃ l, IsPullback l (cubeHomotopy m (mergeHomotopy S n)) (cubeConn _ 0) c.hom :=
    ⟨_, .of_right' H₁ H₂⟩
  have := H.isIso_fst_of_isIso
  rw [← l.height_apply_eq_height, ← c.hom.height_apply_eq_height,
    ← Scheme.Hom.comp_apply, ← H.w, Scheme.Hom.comp_apply]
  exact height_eq_height_cubeConn_add_one 0
    ((Scheme.Hom.isFiberGenericPoint_iff_of_isPullback H y).mp hy)

/-! ### The homotopy between two faces of a simplex -/

/-- The homotopy moving the face of the algebraic `(n + 1)`-simplex opposite to the vertex `1` to
the face opposite to the vertex `0`, along straight lines. -/
def faceHomotopy (S : Scheme.{u}) (n : ℕ) :
    𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin n); S)) ⟶ 𝔸(ULift.{u} (Fin (n + 1)); S) :=
  lineHomotopy (simplexMap S (Fin.succAbove 1)) (simplexMap S (Fin.succAbove 0))

/-- The homotopy between the two faces is a straight-line homotopy. -/
lemma faceHomotopy_def (S : Scheme.{u}) (n : ℕ) : faceHomotopy S n =
    lineHomotopy (simplexMap S (Fin.succAbove 1)) (simplexMap S (Fin.succAbove 0)) :=
  (rfl)

instance (B : Scheme.{u}) [S.Over B] : (faceHomotopy S n).IsOver B := by
  unfold faceHomotopy
  infer_instance

/-- The homotopy starts at the face opposite to the vertex `1`. -/
@[reassoc (attr := simp)]
lemma homOfVector_zero_faceHomotopy :
    homOfVector (𝟙 _) (fun _ ↦ 0) ≫ faceHomotopy S n = simplexMap S (Fin.succAbove 1) :=
  homOfVector_zero_lineHomotopy _ _

/-- The homotopy ends at the face opposite to the vertex `0`. -/
@[reassoc (attr := simp)]
lemma homOfVector_one_faceHomotopy :
    homOfVector (𝟙 _) (fun _ ↦ 1) ≫ faceHomotopy S n = simplexMap S (Fin.succAbove 0) :=
  homOfVector_one_lineHomotopy (by simp)

/-- The barycentric coordinate `t₀` pulls back to `(1 - s) t₀`. -/
@[simp]
lemma faceHomotopy_appTop_simplexCoord_zero :
    (faceHomotopy S n).appTop (simplexCoord S (n + 1) 0) =
      (1 - coord _ (ULift.up 0)) * mixedSimplexCoord (ULift.{u} (Fin 1)) S n 0 := by
  rw [faceHomotopy, lineHomotopy_appTop_simplexCoord,
    simplexMap_appTop_simplexCoord_of_iff fun _ ↦ Fin.succAbove_eq_zero_iff one_ne_zero,
    simplexMap_appTop_simplexCoord, mixedSimplexCoord_def]
  simp

/-- The barycentric coordinate `t₁` pulls back to `s t₀`. -/
@[simp]
lemma faceHomotopy_appTop_simplexCoord_one :
    (faceHomotopy S n).appTop (simplexCoord S (n + 1) 1) =
      coord _ (ULift.up 0) * mixedSimplexCoord (ULift.{u} (Fin 1)) S n 0 := by
  rw [faceHomotopy, lineHomotopy_appTop_simplexCoord, simplexMap_appTop_simplexCoord,
    simplexMap_appTop_simplexCoord_of_iff (j := 0) fun l ↦ by simp [Fin.succ_eq_one_iff],
    mixedSimplexCoord_def]
  simp [Fin.succAbove_ne]

/-- The barycentric coordinates `t₂, t₃, …` pull back to `t₁, t₂, …`. -/
@[simp]
lemma faceHomotopy_appTop_simplexCoord_succ_succ (i : Fin n) :
    (faceHomotopy S n).appTop (simplexCoord S (n + 1) i.succ.succ) =
      mixedSimplexCoord (ULift.{u} (Fin 1)) S n i.succ := by
  have h (l) : Fin.succAbove 1 l = i.succ.succ ↔ l = i.succ := by
    rw [← Fin.one_succAbove_succ, Fin.succAbove_right_inj]
  rw [faceHomotopy, lineHomotopy_appTop_simplexCoord, simplexMap_appTop_simplexCoord_of_iff h,
    simplexMap_appTop_simplexCoord_of_iff (j := i.succ) fun l ↦ by simp, mixedSimplexCoord_def]
  ring

/-- The homotopy between the two faces is constant after merging the vertices `0` and `1`. -/
@[reassoc (attr := simp)]
lemma faceHomotopy_cubeForget_zero :
    faceHomotopy S n ≫ cubeForget S 0 = 𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin n); S)) ↘ _ := by
  have h₁ : simplexMap S (Fin.succAbove (1 : Fin (n + 2))) ≫ cubeForget S 0 = 𝟙 _ :=
    simplexMap_succAbove_succ_cubeForget 0
  have h₀ : simplexMap S (Fin.succAbove (0 : Fin (n + 2))) ≫ cubeForget S 0 = 𝟙 _ :=
    simplexMap_succAbove_castSucc_cubeForget 0
  rw [faceHomotopy, ← simplexMap_predAbove, lineHomotopy_simplexMap, simplexMap_predAbove, h₁, h₀,
    lineHomotopy_self, Category.comp_id]

/-- **Dimensions of closures under the homotopy between two faces.** Let `y` be a point of the
`(n + 1)`-cube over the `l`-simplex, and `z` its image in the `n`-cube over the `(l + 1)`-simplex
under the homotopy `AlgebraicGeometry.AffineSpace.faceHomotopy`. Then `dim {y}⁻ ≤ dim {z}⁻`, unless
`z` lies over the intersection of the two faces, and then `dim {y}⁻ ≤ dim {z}⁻ + 1`. -/
theorem height_le_height_cubeHomotopy_faceHomotopy_or [IsLocallyNoetherian S]
    (y : 𝔸(ULift.{u} (Fin (n + 1)); 𝔸(ULift.{u} (Fin l); S))) :
    Order.height y ≤ Order.height (cubeHomotopy n (faceHomotopy S l) y) ∨
      Order.height y ≤ Order.height (cubeHomotopy n (faceHomotopy S l) y) + 1 ∧
        cubeHomotopy n (faceHomotopy S l) y ∈
          Set.range (map (ULift.{u} (Fin n)) (simplexMap S (Fin.succAbove 1))) ∩
            Set.range (map (ULift.{u} (Fin n)) (simplexMap S (Fin.succAbove 0))) := by
  have : IsLocallyNoetherian 𝔸(ULift.{u} (Fin (l + 1)); S) :=
    LocallyOfFiniteType.isLocallyNoetherian (𝔸(ULift.{u} (Fin (l + 1)); S) ↘ S)
  let H := cubeHomotopy n (faceHomotopy S l)
  let r := map (ULift.{u} (Fin (n + 1))) (cubeForget S (0 : Fin (l + 1)))
  -- The graph of the homotopy, a section of the map `r` of affine spaces over the simplices.
  let b : 𝔸(ULift.{u} (Fin (n + 1)); 𝔸(ULift.{u} (Fin l); S)) ⟶
      𝔸(ULift.{u} (Fin (n + 1)); 𝔸(ULift.{u} (Fin (l + 1)); S)) :=
    homOfVector (reindex (fun _ ↦ ULift.up 0) _ ≫ faceHomotopy S l) (coord _)
  have hbH : b ≫ cubeForget _ 0 = H := hom_ext (by simp [b, H]) fun j ↦ by
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, cubeForget_appTop_coord, b, H,
      homOfVector_appTop_coord, cubeHomotopy_appTop_coord, Fin.succAbove_zero]
  have hbr : b ≫ r = 𝟙 _ := hom_ext (by simp [b, r]) fun j ↦ by
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, b, r, map_appTop_coord,
      homOfVector_appTop_coord, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  have : IsSeparated r := MorphismProperty.of_isPullback (isPullback_map _).flip inferInstance
  have := b.isClosedImmersion_of_comp_eq_id hbr
  have hbH' (y) : cubeForget _ 0 (b y) = H y := by rw [← hbH, Scheme.Hom.comp_apply]
  by_cases hy : (cubeForget 𝔸(ULift.{u} (Fin (l + 1)); S) (0 : Fin (n + 1))).IsFiberGenericPoint
    (b y)
  swap
  · left
    rw [← b.height_apply_eq_height]
    have h :=
      TauCeti.AlgebraicGeometry.height_add_one_le_height_add_of_not_isFiberGenericPoint _ 1 hy
    rw [hbH', Nat.cast_one] at h
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h
  refine .inr ⟨?_, ?_⟩
  · rw [← b.height_apply_eq_height, height_eq_height_cubeForget_add_one 0 hy, hbH']
  -- The closed image of `b` contains the whole fibre through `b y`, and so its points with
  -- homotopy parameter `0` and `1`.
  have key (a : Γ(𝔸(ULift.{u} (Fin (l + 1)); S), ⊤)) (a' : Γ(𝔸(ULift.{u} (Fin l); S), ⊤))
      {φ : Fin (l + 1) → Fin (l + 2)} (ha : (cubeForget S 0).appTop a' = a)
      (hφ : homOfVector (𝟙 _) (fun _ ↦ a') ≫ faceHomotopy S l = simplexMap S φ) :
      H y ∈ Set.range (map (ULift.{u} (Fin n)) (simplexMap S φ)) := by
    obtain ⟨y', hy'⟩ := (hy.specializes ((TauCeti.AlgebraicGeometry.section_apply
      (cubeFace_cubeForget 0 a) (H y)).trans (hbH' y).symm)).mem_closed
        b.isClosedEmbedding.isClosed_range ⟨y, rfl⟩
    refine ⟨map _ (cubeForget S 0) (H y), ?_⟩
    have h₁ : y' = cubeFace _ 0 a' (map _ (cubeForget S 0) (H y)) := by
      rw [← Scheme.Hom.comp_apply, map_cubeFace, ha, Scheme.Hom.comp_apply, ← hy']
      exact (TauCeti.AlgebraicGeometry.section_apply hbr y').symm
    rw [← hφ, ← cubeFace_zero_cubeHomotopy, Scheme.Hom.comp_apply, ← h₁, ← hbH', hy']
    exact TauCeti.AlgebraicGeometry.section_apply (cubeFace_cubeForget 0 a) _
  exact ⟨key 0 0 (map_zero _) homOfVector_zero_faceHomotopy,
    key 1 1 (map_one _) homOfVector_one_faceHomotopy⟩

/-- Merging the first two vertices fixes the faces that do not contain the vertex `0`, so the
homotopy `AlgebraicGeometry.AffineSpace.mergeHomotopy` is constant on them. -/
lemma map_simplexMap_mergeHomotopy_of_ne {φ : Fin (l + 1) → Fin (n + 2)} (hφ : ∀ i, φ i ≠ 0) :
    map (ULift.{u} (Fin 1)) (simplexMap S φ) ≫ mergeHomotopy S n =
      𝔸(ULift.{u} (Fin 1); 𝔸(ULift.{u} (Fin l); S)) ↘ _ ≫ simplexMap S φ := by
  have h : Fin.succAbove 0 ∘ Fin.predAbove 0 ∘ φ = φ :=
    funext fun i ↦ Fin.succ_predAbove_zero (hφ i)
  rw [mergeHomotopy, map_lineHomotopy, Category.comp_id, ← simplexMap_predAbove, simplexMap_comp,
    simplexMap_comp, Function.comp_assoc, h, lineHomotopy_self]

/-- On a face whose first vertex is `0`, and no other, the homotopy
`AlgebraicGeometry.AffineSpace.mergeHomotopy` is the homotopy between two faces of a simplex with
one more vertex, followed by a map of simplices. The additional vertex is the image `1` of the
vertex `0`. -/
lemma map_simplexMap_mergeHomotopy_of_eq {φ : Fin (l + 1) → Fin (n + 2)} (h₀ : φ 0 = 0)
    (hφ : ∀ i, i ≠ 0 → φ i ≠ 0) :
    map (ULift.{u} (Fin 1)) (simplexMap S φ) ≫ mergeHomotopy S n =
      faceHomotopy S l ≫
        simplexMap S (Fin.cons 0 (Fin.succAbove 0 ∘ Fin.predAbove 0 ∘ φ) : Fin (l + 2) → _) := by
  have h (i) (hi : i ≠ 0) : Fin.succAbove 0 (Fin.predAbove 0 (φ i)) = φ i :=
    Fin.succ_predAbove_zero (hφ i hi)
  rw [mergeHomotopy, map_lineHomotopy, Category.comp_id, ← simplexMap_predAbove, simplexMap_comp,
    simplexMap_comp, faceHomotopy, lineHomotopy_simplexMap, simplexMap_comp, simplexMap_comp]
  congr 2
  funext i
  cases i using Fin.cases with
  | zero => simp [h₀]
  | succ i =>
    cases l with
    | zero => exact i.elim0
    | succ l =>
      simp only [Function.comp_apply, Fin.one_succAbove_succ, Fin.cons_succ, h _ i.succ_ne_zero]

end AlgebraicGeometry.AffineSpace
