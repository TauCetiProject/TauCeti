/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Comma.Over.Pullback

/-!
# Points of a base change along a Cartesian square

Let `G` be an object over `S`, and let `g : G' ⟶ G` lie over `f : S' ⟶ S` and form a pullback
square with the structure morphisms, so that `G'` is a base change of `G` along `f`. For an object
`T` over `S'`, composition with `g` identifies the morphisms `T ⟶ G'` over `S'` with the morphisms
`T ⟶ G` over `S`, where `T` is viewed over `S` through `f`
(`CategoryTheory.Over.homEquivOfIsPullback`).

Only the given square has to be a pullback: the category need not have any other pullbacks. If
pullbacks along `f` exist, then for the chosen base change `(Over.pullback f).obj G` this is the
inverse of transposition along `Over.map f ⊣ Over.pullback f`. The analogue for a presheaf in
place of `G` is `CategoryTheory.IsPullback.representableByOverMap`.

The lift formula for `S' ×_S X` and its comparison with the adjunction generalize results for
schemes by Axel Delaval, Jie Xu and Shitan Xu (#68320, #51372).

## Main definitions

* `CategoryTheory.Over.homEquivOfIsPullback hg T`: the equivalence between the `T`-points of `G'`
  and those of `G`, for a pullback square `hg`.
* `CategoryTheory.Over.homEquivPullbackLeft`: the case of `S' ×_S X`, for `g : S' ⟶ S` and
  `f : X ⟶ S`.

## Main results

* `CategoryTheory.Over.homEquivOfIsPullback_apply_left` and
  `CategoryTheory.Over.homEquivOfIsPullback_symm_apply_left_comp`: a point and the corresponding
  point differ by composition with `g`, and
  `CategoryTheory.Over.eq_homEquivOfIsPullback_symm_apply_iff` characterises the inverse by this.
* `CategoryTheory.Over.homEquivOfIsPullback_eq_map_comp` and
  `CategoryTheory.Over.bijective_map_comp_of_isPullback`: for a projection `q` given as a morphism
  over `S`, the equivalence is `x ↦ (Over.map f).map x ≫ q`, so this map is bijective.
* `CategoryTheory.Over.homEquivOfIsPullback_symm_apply`: the inverse is given by the lift to the
  pullback of the point of `G` and the structure morphism of `T`.
* `CategoryTheory.Over.homEquivOfIsPullback_comp` and
  `CategoryTheory.Over.homEquivOfIsPullback_comp_right`: naturality in `T` and in `G`, with
  `homEquivOfIsPullback_symm_comp` and `homEquivOfIsPullback_symm_comp_right` for the inverse.
* `CategoryTheory.Over.homEquivOfIsPullback_id` and
  `CategoryTheory.Over.homEquivOfIsPullback_paste_horiz`: the equivalences for the identity square
  and for a pasted square.
* `CategoryTheory.Over.homEquivOfIsPullback_eq_mapPullbackAdj_homEquiv_symm`: comparison with
  the adjunction `Over.map f ⊣ Over.pullback f` for the chosen pullback.
* `CategoryTheory.Over.homEquivPullbackLeft_comp_pullbackLeftHom` and
  `CategoryTheory.Over.homEquivPullbackLeft_symm_comp_pullbackLeftHom`: naturality of
  `homEquivPullbackLeft` and of its inverse in the family over `S`.
* `CategoryTheory.Over.mapPullbackAdj_homEquiv_symm_comp_pullbackLeftIso_hom` and
  `CategoryTheory.Over.homEquivPullbackLeft_symm_comp_pullbackLeftIso_hom`: when pullbacks along
  `g` exist, exchanging the factors of `S' ×_S X` identifies `homEquivPullbackLeft` with the
  inverse of transposition along `Over.map g ⊣ Over.pullback g`. The first identity remains true
  after composing with the base change of a morphism `h : Over.mk f ⟶ Z`
  (`CategoryTheory.Over.mapPullbackAdj_homEquiv_symm_comp_pullbackLeftIso_hom_comp_map`).
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Over

variable {C : Type*} [Category* C] {S S' : C} {f : S' ⟶ S} {G : Over S} {G' : Over S'}
  {g : G'.left ⟶ G.left}

/-- **Points of a base change.** If `G'` is a base change of `G` along `f : S' ⟶ S`, with
projection `g : G' ⟶ G`, then the points of `G'` over `S'` with values in `T` are the points of `G`
over `S` with values in `T`, by composition with `g`. -/
noncomputable def homEquivOfIsPullback (hg : IsPullback g G'.hom G.hom f) (T : Over S') :
    (T ⟶ G') ≃ ((Over.map f).obj T ⟶ G) where
  toFun x := Over.homMk (x.left ≫ g) (by simp [hg.w])
  invFun y := Over.homMk (hg.lift y.left T.hom (by simp)) (by simp)
  left_inv x := hom_ext_of_isPullback hg (by simp)
  right_inv y := by ext1; simp

variable (hg : IsPullback g G'.hom G.hom f) {T U : Over S'}

/-- The point of `G` corresponding to a point `x` of `G'` is `x ≫ g`, as a morphism over `S`. This
is not a `simp` lemma, because `homEquivOfIsPullback_apply_left` gives the underlying morphism. -/
theorem homEquivOfIsPullback_apply (x : T ⟶ G') :
    homEquivOfIsPullback hg T x =
      Over.homMk (U := (Over.map f).obj T) (x.left ≫ g) (by simp [hg.w]) :=
  (rfl)

/-- The point of `G'` corresponding to a point `y` of `G` is the lift to the pullback given by `y`
and the structure morphism of `T`. This is not a `simp` lemma, because
`homEquivOfIsPullback_symm_apply_left_comp` gives its composite with the projection. -/
theorem homEquivOfIsPullback_symm_apply (y : (Over.map f).obj T ⟶ G) :
    (homEquivOfIsPullback hg T).symm y =
      Over.homMk (hg.lift y.left T.hom (by simp)) (by simp) :=
  (rfl)

/-- The underlying morphism of the point of `G` corresponding to a point `x` of `G'` is the
composite of `x` with the projection. -/
@[simp]
theorem homEquivOfIsPullback_apply_left (x : T ⟶ G') :
    (homEquivOfIsPullback hg T x).left = x.left ≫ g := by
  simp [homEquivOfIsPullback_apply]

/-- If the projection is the underlying morphism of `q : f_! G' ⟶ G`, then the point of `G`
corresponding to a point `x` of `G'` is the image of `x` followed by `q`. -/
theorem homEquivOfIsPullback_eq_map_comp {q : (Over.map f).obj G' ⟶ G}
    (hq : IsPullback q.left G'.hom G.hom f) (x : T ⟶ G') :
    homEquivOfIsPullback hq T x = (Over.map f).map x ≫ q := by
  ext1
  simp

/-- If the square given by a morphism `q : f_! G' ⟶ G` over `S` is a pullback, then the points of
`G'` over `T` are the points of `G` over `T`, by composition with `q`. -/
theorem bijective_map_comp_of_isPullback {q : (Over.map f).obj G' ⟶ G}
    (hq : IsPullback q.left G'.hom G.hom f) (T : Over S') :
    Function.Bijective fun x : T ⟶ G' ↦ (Over.map f).map x ≫ q :=
  funext (homEquivOfIsPullback_eq_map_comp hq (T := T)) ▸ (homEquivOfIsPullback hq T).bijective

/-- The point of `G'` corresponding to a point `y` of `G` lies over `y`. -/
@[reassoc (attr := simp)]
theorem homEquivOfIsPullback_symm_apply_left_comp (y : (Over.map f).obj T ⟶ G) :
    ((homEquivOfIsPullback hg T).symm y).left ≫ g = y.left := by
  simp [homEquivOfIsPullback_symm_apply]

/-- A point `x` of `G'` corresponds to the point `y` of `G` exactly when `x ≫ g = y`. -/
theorem eq_homEquivOfIsPullback_symm_apply_iff {x : T ⟶ G'} {y : (Over.map f).obj T ⟶ G} :
    x = (homEquivOfIsPullback hg T).symm y ↔ x.left ≫ g = y.left := by
  rw [Equiv.eq_symm_apply, Over.OverMorphism.ext_iff, homEquivOfIsPullback_apply_left]

/-- `homEquivOfIsPullback` is natural in the test object `T`. -/
theorem homEquivOfIsPullback_comp (q : U ⟶ T) (x : T ⟶ G') :
    homEquivOfIsPullback hg U (q ≫ x) = (Over.map f).map q ≫ homEquivOfIsPullback hg T x := by
  ext1
  simp

/-- The inverse of `homEquivOfIsPullback` is natural in the test object `T`. -/
theorem homEquivOfIsPullback_symm_comp (q : U ⟶ T) (y : (Over.map f).obj T ⟶ G) :
    (homEquivOfIsPullback hg U).symm ((Over.map f).map q ≫ y) =
      q ≫ (homEquivOfIsPullback hg T).symm y := by
  rw [Equiv.symm_apply_eq, homEquivOfIsPullback_comp, Equiv.apply_symm_apply]

/-- `homEquivOfIsPullback` is natural in `G`: for base changes `G'` of `G` and `H'` of `H` along the
same morphism, and compatible morphisms `φ' : G' ⟶ H'` and `φ : G ⟶ H`, composition with `φ'`
corresponds to composition with `φ`. -/
theorem homEquivOfIsPullback_comp_right {H : Over S} {H' : Over S'} {h : H'.left ⟶ H.left}
    (hh : IsPullback h H'.hom H.hom f) (φ' : G' ⟶ H') (φ : G ⟶ H)
    (w : φ'.left ≫ h = g ≫ φ.left) (x : T ⟶ G') :
    homEquivOfIsPullback hh T (x ≫ φ') = homEquivOfIsPullback hg T x ≫ φ := by
  ext1
  simp [w]

/-- The inverse of `homEquivOfIsPullback` is natural in `G`: for base changes `G'` of `G` and `H'`
of `H` along the same morphism, and compatible morphisms `φ' : G' ⟶ H'` and `φ : G ⟶ H`, composition
with `φ` corresponds to composition with `φ'`. -/
theorem homEquivOfIsPullback_symm_comp_right {H : Over S} {H' : Over S'} {h : H'.left ⟶ H.left}
    (hh : IsPullback h H'.hom H.hom f) (φ' : G' ⟶ H') (φ : G ⟶ H)
    (w : φ'.left ≫ h = g ≫ φ.left) (y : (Over.map f).obj T ⟶ G) :
    (homEquivOfIsPullback hh T).symm (y ≫ φ) = (homEquivOfIsPullback hg T).symm y ≫ φ' := by
  rw [Equiv.symm_apply_eq, homEquivOfIsPullback_comp_right hg hh φ' φ w, Equiv.apply_symm_apply]

/-- For the identity square, a point corresponds to itself, with values in `(Over.map (𝟙 S)).obj T`
in place of `T`. -/
theorem homEquivOfIsPullback_id {T : Over S} (x : T ⟶ G) :
    homEquivOfIsPullback (.id_horiz G.hom) T x = (Over.mapId S).hom.app T ≫ x := by
  ext1
  simp

/-- For a pasted square, the equivalence is the composite of those of the two squares. -/
theorem homEquivOfIsPullback_paste_horiz {S'' : C} {f' : S'' ⟶ S'} {G'' : Over S''}
    {g' : G''.left ⟶ G'.left} (hg' : IsPullback g' G''.hom G'.hom f') {T : Over S''}
    (x : T ⟶ G'') :
    homEquivOfIsPullback (hg'.paste_horiz hg) T x =
      (Over.mapComp f' f).hom.app T ≫
        homEquivOfIsPullback hg ((Over.map f').obj T) (homEquivOfIsPullback hg' T x) := by
  ext1
  simp

/-- For the chosen base change `(Over.pullback f).obj G`, the equivalence is the inverse of
transposition along `Over.map f ⊣ Over.pullback f`. This is not a `simp` lemma, because
`homEquivOfIsPullback_symm_apply_left_comp` would no longer apply to the right-hand side. -/
theorem homEquivOfIsPullback_eq_mapPullbackAdj_homEquiv_symm [HasPullbacksAlong f] (G : Over S)
    (T : Over S') :
    homEquivOfIsPullback (G' := (Over.pullback f).obj G) (.of_hasPullback G.hom f) T =
      ((Over.mapPullbackAdj f).homEquiv T G).symm := by
  ext x : 2
  simp

section LeftOrdered

variable {X : C} (g : S' ⟶ S) (f : X ⟶ S) [HasPullback g f]

/-- For `T` over `S'`, the second projection identifies `T`-points of `S' ×_S X` over `S'`
with points of `X` over `S` on the same object `T` viewed over `S` via `g`. -/
noncomputable abbrev homEquivPullbackLeft (T : Over S') :
    (T ⟶ Over.mk (pullback.fst g f)) ≃ ((Over.map g).obj T ⟶ Over.mk f) :=
  homEquivOfIsPullback (G := .mk f) (G' := .mk (pullback.fst g f))
    (IsPullback.of_hasPullback g f).flip T

/-- The first projection of the point of `S' ×_S X` corresponding to a point of `X` is the
structure morphism of `T`. -/
@[reassoc (attr := simp)]
theorem homEquivPullbackLeft_symm_apply_fst {T : Over S'} (y : (Over.map g).obj T ⟶ Over.mk f) :
    ((homEquivPullbackLeft g f T).symm y).left ≫ pullback.fst g f = T.hom :=
  Over.w _

/-- A `T`-point of `S' ×_S X` is the lift of `T.hom` and the corresponding point of `X`. -/
theorem left_eq_pullback_lift_homEquivPullbackLeft {T : Over S'}
    (x : T ⟶ Over.mk (pullback.fst g f)) :
    x.left = pullback.lift (f := g) (g := f) T.hom (homEquivPullbackLeft g f T x).left
      (Over.w (homEquivPullbackLeft g f T x)).symm := by
  apply pullback.hom_ext
  · exact (Over.w x).trans (pullback.lift_fst _ _ _).symm
  · simp

/-- `homEquivPullbackLeft` is natural in the family over `S`: composing a point of `S' ×_S Y` with
the base change of `h : Y ⟶ Z` corresponds to composing the point of `Y` with `h`. -/
@[simp]
theorem homEquivPullbackLeft_comp_pullbackLeftHom {Y Z : Over S} [HasPullback g Y.hom]
    [HasPullback g Z.hom] (h : Y ⟶ Z) {T : Over S'} (x : T ⟶ Over.mk (pullback.fst g Y.hom)) :
    homEquivPullbackLeft g Z.hom T (x ≫ pullbackLeftHom g h) =
      homEquivPullbackLeft g Y.hom T x ≫ h := by
  exact homEquivOfIsPullback_comp_right (G := Y) (G' := .mk (pullback.fst g Y.hom))
    (H := Z) (H' := .mk (pullback.fst g Z.hom)) (IsPullback.of_hasPullback g Y.hom).flip
    (IsPullback.of_hasPullback g Z.hom).flip (pullbackLeftHom g h) h
    (by rw [pullbackLeftHom_left, pullbackLeftMap_snd]) x

/-- The inverse of `homEquivPullbackLeft` is natural in the family over `S`: composing a point of
`Y` with `h : Y ⟶ Z` corresponds to composing the point of `S' ×_S Y` with the base change of `h`.
This is not a `simp` lemma, because its left-hand side matches every composite into `Z`. -/
theorem homEquivPullbackLeft_symm_comp_pullbackLeftHom {Y Z : Over S} [HasPullback g Y.hom]
    [HasPullback g Z.hom] (h : Y ⟶ Z) {T : Over S'} (y : (Over.map g).obj T ⟶ Y) :
    (homEquivPullbackLeft g Z.hom T).symm (y ≫ h) =
      (homEquivPullbackLeft g Y.hom T).symm y ≫ pullbackLeftHom g h := by
  rw [Equiv.symm_apply_eq, homEquivPullbackLeft_comp_pullbackLeftHom, Equiv.apply_symm_apply]

end LeftOrdered

attribute [local instance] hasPullback_symmetry in
/-- When pullbacks along `g` exist, postcomposing a point of `S' ×_S X` with the factor
exchange `pullbackLeftIso g f` and applying inverse transposition under
`Over.map g ⊣ Over.pullback g` gives the point of `X` obtained by the second projection. -/
theorem mapPullbackAdj_homEquiv_symm_comp_pullbackLeftIso_hom {X : C} (g : S' ⟶ S) (f : X ⟶ S)
    [HasPullbacksAlong g] {T : Over S'} (x : T ⟶ Over.mk (pullback.fst g f)) :
    ((Over.mapPullbackAdj g).homEquiv T (.mk f)).symm (x ≫ (pullbackLeftIso g f).hom) =
      homEquivPullbackLeft g f T x := by
  ext1
  -- The target of `pullbackLeftIso g f` is `(Over.pullback g).obj (Over.mk f)` by definition.
  exact (Over.mapPullbackAdj_homEquiv_symm_left g (.mk f) T _).trans (by simp)

attribute [local instance] hasPullback_symmetry in
/-- When pullbacks along `g` exist, transposing a point of `X` under `Over.map g ⊣ Over.pullback g`
gives the corresponding point of `S' ×_S X` followed by the factor exchange
`pullbackLeftIso g f`. -/
theorem homEquivPullbackLeft_symm_comp_pullbackLeftIso_hom {X : C} (g : S' ⟶ S) (f : X ⟶ S)
    [HasPullbacksAlong g] {T : Over S'} (y : (Over.map g).obj T ⟶ Over.mk f) :
    (homEquivPullbackLeft g f T).symm y ≫ (pullbackLeftIso g f).hom =
      (Over.mapPullbackAdj g).homEquiv T (.mk f) y := by
  rw [← Equiv.symm_apply_eq, mapPullbackAdj_homEquiv_symm_comp_pullbackLeftIso_hom,
    Equiv.apply_symm_apply]

attribute [local instance] hasPullback_symmetry in
/-- When pullbacks along `g` exist, postcomposing a point of `S' ×_S X` with the factor exchange
and the base change of `h : Over.mk f ⟶ Z`, then applying inverse transposition under
`Over.map g ⊣ Over.pullback g`, gives the corresponding point of `X` followed by `h`. -/
theorem mapPullbackAdj_homEquiv_symm_comp_pullbackLeftIso_hom_comp_map {X : C} (g : S' ⟶ S)
    (f : X ⟶ S) [HasPullbacksAlong g] {Z : Over S} (h : Over.mk f ⟶ Z) {T : Over S'}
    (x : T ⟶ Over.mk (pullback.fst g f)) :
    ((Over.mapPullbackAdj g).homEquiv T Z).symm
        (x ≫ (pullbackLeftIso g f).hom ≫ (Over.pullback g).map h) =
      homEquivPullbackLeft g f T x ≫ h := by
  rw [← mapPullbackAdj_homEquiv_symm_comp_pullbackLeftIso_hom, ← Category.assoc]
  -- The target of `pullbackLeftIso g f` is `(Over.pullback g).obj (Over.mk f)` by definition.
  exact (Over.mapPullbackAdj g).homEquiv_naturality_right_symm (Y := Over.mk f)
    (x ≫ (pullbackLeftIso g f).hom) h

attribute [local instance] hasPullback_symmetry in
/-- When pullbacks along `g` exist, applying inverse transposition under
`Over.map g ⊣ Over.pullback g` to the factor exchange followed by the base change of
`h : Over.mk f ⟶ Z` gives the second projection of `S' ×_S X` followed by `h`. -/
theorem mapPullbackAdj_homEquiv_symm_pullbackLeftIso_hom_comp_map {X : C} (g : S' ⟶ S)
    (f : X ⟶ S) [HasPullbacksAlong g] {Z : Over S} (h : Over.mk f ⟶ Z) :
    ((Over.mapPullbackAdj g).homEquiv _ Z).symm
        ((pullbackLeftIso g f).hom ≫ (Over.pullback g).map h) =
      homEquivPullbackLeft g f _ (𝟙 _) ≫ h := by
  simpa only [Category.id_comp] using
    mapPullbackAdj_homEquiv_symm_comp_pullbackLeftIso_hom_comp_map g f h (𝟙 _)

end CategoryTheory.Over
