/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.CategoryTheory.Comma.Over.IsPullback
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Over.MonHom
import TauCeti.CategoryTheory.Monoidal.Cartesian.Hom
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Points of the base change of a monoid object

Let `G` be a monoid object over `S` and `G'` a monoid object over `S'`, and let `g : G' ⟶ G` lie
over `f : S' ⟶ S`, form a pullback square with the structure morphisms and be compatible with the
multiplications, so that `G'` is the base change of `G` along `f`. By
`CategoryTheory.Over.homEquivOfIsPullback`, composition with `g` identifies the points of `G'` over
`S'` with the points of `G` over `S`. This file shows that this is an isomorphism of monoids
(`CategoryTheory.Over.homMulEquivOfIsPullback`). In particular the sections of `G'` are the points
of `G` with values in `S'` (`CategoryTheory.Over.sectionsMulEquivOfIsPullback`).

The compatibility with the multiplications is a hypothesis on underlying morphisms: `g` carries the
multiplication of `G'` to that of `G`. The units need no separate hypothesis. Base change of
sections, from the sections of `G` to those of `G'`, is `CategoryTheory.Over.sectionsPullback` in
`TauCeti.CategoryTheory.Monoidal.Cartesian.Over.Sections`.

## Main definitions

* `CategoryTheory.Over.homMulEquivOfIsPullback hg hμ T`: the isomorphism between the monoids of
  points of `G'` and of `G` with values in an object `T` over `S'`.
* `CategoryTheory.Over.sectionsMulEquivOfIsPullback hg hμ`: the isomorphism between the monoid of
  sections of `G'` and the monoid of points of `G` with values in `S'`.
* `CategoryTheory.Over.sectionsMulEquivPullback`: sections of the chosen pullback are points
  over the base map, compatibly with multiplication.

## Main results

* `CategoryTheory.Over.homMulEquivOfIsPullback_apply_left` and
  `CategoryTheory.Over.homMulEquivOfIsPullback_symm_apply_left_comp`: a point and the corresponding
  point differ by composition with `g`, and
  `CategoryTheory.Over.eq_homMulEquivOfIsPullback_symm_apply_iff` characterises the inverse by this.
* `CategoryTheory.Over.homMulEquivOfIsPullback_comp` and
  `CategoryTheory.Over.homMulEquivOfIsPullback_comp_right`: naturality in `T` and in `G`, with
  `homMulEquivOfIsPullback_symm_comp` and `homMulEquivOfIsPullback_symm_comp_right` for the inverse.
* `CategoryTheory.Over.sectionsMulEquivOfIsPullback_apply_left` and
  `CategoryTheory.Over.sectionsMulEquivOfIsPullback_symm_apply_left_comp`: a section and the
  corresponding point differ by composition with `g`, and
  `CategoryTheory.Over.eq_sectionsMulEquivOfIsPullback_symm_apply_iff` characterises the inverse.

Compatibility with the identity square and with pasting is stated for the bare equivalence, in
`CategoryTheory.Over.homEquivOfIsPullback_id` and
`CategoryTheory.Over.homEquivOfIsPullback_paste_horiz`. By
`CategoryTheory.Over.homMulEquivOfIsPullback_apply` these also describe the isomorphism of monoids.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace CategoryTheory.Over

attribute [local instance] Over.cartesianMonoidalCategory

variable {C : Type*} [Category* C] [HasPullbacks C] {S S' : C} {f : S' ⟶ S}
  {G : Over S} {G' : Over S'} {g : G'.left ⟶ G.left} [MonObj G] [MonObj G']

/-- **Points of the base change of a monoid object.** If the monoid object `G'` is the base change
of the monoid object `G` along `f : S' ⟶ S`, compatibly with the multiplications, then the points of
`G'` over `S'` and the points of `G` over `S` with values in `T` are isomorphic monoids, by
composition with the projection. -/
noncomputable def homMulEquivOfIsPullback (hg : IsPullback g G'.hom G.hom f)
    (hμ : μ[G'].left ≫ g = pullback.map _ _ _ _ g g f hg.w.symm hg.w.symm ≫ μ[G].left)
    (T : Over S') : (T ⟶ G') ≃* ((Over.map f).obj T ⟶ G) where
  toEquiv := homEquivOfIsPullback hg T
  map_mul' x y := by
    -- `(Over.map f).obj T` is `Over.mk (T.hom ≫ f)` by definition
    simpa only [Equiv.toFun_as_coe, homEquivOfIsPullback_apply] using
      homMk_mul_left_comp_of_mul_left_comp hg.w hμ x y

variable (hg : IsPullback g G'.hom G.hom f)
  (hμ : μ[G'].left ≫ g = pullback.map _ _ _ _ g g f hg.w.symm hg.w.symm ≫ μ[G].left)
  {T U : Over S'}

/-- The isomorphism of monoids has the equivalence `homEquivOfIsPullback` as underlying function.
This is not a `simp` lemma, because the right-hand side no longer shows that products are
preserved. -/
theorem homMulEquivOfIsPullback_apply (x : T ⟶ G') :
    homMulEquivOfIsPullback hg hμ T x = homEquivOfIsPullback hg T x :=
  (rfl)

/-- The inverse of the isomorphism of monoids has the inverse of `homEquivOfIsPullback` as
underlying function. This is not a `simp` lemma, because the right-hand side no longer shows that
products are preserved. -/
theorem homMulEquivOfIsPullback_symm_apply (y : (Over.map f).obj T ⟶ G) :
    (homMulEquivOfIsPullback hg hμ T).symm y = (homEquivOfIsPullback hg T).symm y :=
  (rfl)

/-- The underlying morphism of the point of `G` corresponding to a point `x` of `G'` is the
composite of `x` with the projection. -/
@[simp]
theorem homMulEquivOfIsPullback_apply_left (x : T ⟶ G') :
    (homMulEquivOfIsPullback hg hμ T x).left = x.left ≫ g := by
  rw [homMulEquivOfIsPullback_apply, homEquivOfIsPullback_apply_left]

/-- The point of `G'` corresponding to a point `y` of `G` lies over `y`. -/
@[reassoc (attr := simp)]
theorem homMulEquivOfIsPullback_symm_apply_left_comp (y : (Over.map f).obj T ⟶ G) :
    ((homMulEquivOfIsPullback hg hμ T).symm y).left ≫ g = y.left := by
  rw [homMulEquivOfIsPullback_symm_apply, homEquivOfIsPullback_symm_apply_left_comp]

/-- A point `x` of `G'` corresponds to the point `y` of `G` exactly when `x ≫ g = y`. -/
theorem eq_homMulEquivOfIsPullback_symm_apply_iff {x : T ⟶ G'} {y : (Over.map f).obj T ⟶ G} :
    x = (homMulEquivOfIsPullback hg hμ T).symm y ↔ x.left ≫ g = y.left := by
  rw [homMulEquivOfIsPullback_symm_apply, eq_homEquivOfIsPullback_symm_apply_iff]

/-- `homMulEquivOfIsPullback` is natural in the test object `T`. -/
theorem homMulEquivOfIsPullback_comp (q : U ⟶ T) (x : T ⟶ G') :
    homMulEquivOfIsPullback hg hμ U (q ≫ x) =
      (Over.map f).map q ≫ homMulEquivOfIsPullback hg hμ T x := by
  simp only [homMulEquivOfIsPullback_apply, homEquivOfIsPullback_comp]

/-- The inverse of `homMulEquivOfIsPullback` is natural in the test object `T`. -/
theorem homMulEquivOfIsPullback_symm_comp (q : U ⟶ T) (y : (Over.map f).obj T ⟶ G) :
    (homMulEquivOfIsPullback hg hμ U).symm ((Over.map f).map q ≫ y) =
      q ≫ (homMulEquivOfIsPullback hg hμ T).symm y := by
  simp only [homMulEquivOfIsPullback_symm_apply, homEquivOfIsPullback_symm_comp]

/-- `homMulEquivOfIsPullback` is natural in `G`: for base changes `G'` of `G` and `H'` of `H` along
the same morphism, compatible with the multiplications, and compatible morphisms `φ' : G' ⟶ H'` and
`φ : G ⟶ H`, composition with `φ'` corresponds to composition with `φ`. The morphisms `φ'` and `φ`
need not preserve the multiplications. -/
theorem homMulEquivOfIsPullback_comp_right {H : Over S} {H' : Over S'} {h : H'.left ⟶ H.left}
    [MonObj H] [MonObj H'] (hh : IsPullback h H'.hom H.hom f)
    (hν : μ[H'].left ≫ h = pullback.map _ _ _ _ h h f hh.w.symm hh.w.symm ≫ μ[H].left)
    (φ' : G' ⟶ H') (φ : G ⟶ H) (w : φ'.left ≫ h = g ≫ φ.left) (x : T ⟶ G') :
    homMulEquivOfIsPullback hh hν T (x ≫ φ') = homMulEquivOfIsPullback hg hμ T x ≫ φ := by
  simpa only [homMulEquivOfIsPullback_apply] using
    homEquivOfIsPullback_comp_right hg hh φ' φ w x

/-- The inverse of `homMulEquivOfIsPullback` is natural in `G`: for base changes `G'` of `G` and
`H'` of `H` along the same morphism, compatible with the multiplications, and compatible morphisms
`φ' : G' ⟶ H'` and `φ : G ⟶ H`, composition with `φ` corresponds to composition with `φ'`. The
morphisms `φ'` and `φ` need not preserve the multiplications. -/
theorem homMulEquivOfIsPullback_symm_comp_right {H : Over S} {H' : Over S'} {h : H'.left ⟶ H.left}
    [MonObj H] [MonObj H'] (hh : IsPullback h H'.hom H.hom f)
    (hν : μ[H'].left ≫ h = pullback.map _ _ _ _ h h f hh.w.symm hh.w.symm ≫ μ[H].left)
    (φ' : G' ⟶ H') (φ : G ⟶ H) (w : φ'.left ≫ h = g ≫ φ.left) (y : (Over.map f).obj T ⟶ G) :
    (homMulEquivOfIsPullback hh hν T).symm (y ≫ φ) =
      (homMulEquivOfIsPullback hg hμ T).symm y ≫ φ' := by
  simpa only [homMulEquivOfIsPullback_symm_apply] using
    homEquivOfIsPullback_symm_comp_right hg hh φ' φ w y

/-- **Sections of the base change of a monoid object.** If the monoid object `G'` is the base change
of the monoid object `G` along `f : S' ⟶ S`, compatibly with the multiplications, then the sections
of `G'` and the points of `G` with values in `S'` are isomorphic monoids, by composition with the
projection. -/
noncomputable def sectionsMulEquivOfIsPullback : (𝟙_ (Over S') ⟶ G') ≃* (Over.mk f ⟶ G) :=
  -- `𝟙_ (Over S')` is `Over.mk (𝟙 S')` by definition of the slice category
  (homMulEquivOfIsPullback hg hμ _).trans
    (Hom.mulEquivCongrLeft (mapMkIso (Z := Over.mk f) (𝟙 S') (Category.id_comp f)) G)

/-- The underlying morphism of the point of `G` corresponding to a section `x` of `G'` is the
composite of `x` with the projection. -/
@[simp]
theorem sectionsMulEquivOfIsPullback_apply_left (x : 𝟙_ (Over S') ⟶ G') :
    (sectionsMulEquivOfIsPullback hg hμ x).left = x.left ≫ g := by
  simp [sectionsMulEquivOfIsPullback]

/-- The section of `G'` corresponding to a point `y` of `G` with values in `S'` lies over `y`. -/
@[reassoc (attr := simp)]
theorem sectionsMulEquivOfIsPullback_symm_apply_left_comp (y : Over.mk f ⟶ G) :
    ((sectionsMulEquivOfIsPullback hg hμ).symm y).left ≫ g = y.left := by
  rw [← sectionsMulEquivOfIsPullback_apply_left hg hμ, MulEquiv.apply_symm_apply]

/-- A section `x` of `G'` corresponds to the point `y` of `G` with values in `S'` exactly when
`x ≫ g = y`. -/
theorem eq_sectionsMulEquivOfIsPullback_symm_apply_iff {x : 𝟙_ (Over S') ⟶ G'} {y : Over.mk f ⟶ G} :
    x = (sectionsMulEquivOfIsPullback hg hμ).symm y ↔ x.left ≫ g = y.left := by
  rw [MulEquiv.eq_symm_apply, Over.OverMorphism.ext_iff, sectionsMulEquivOfIsPullback_apply_left]

open scoped CategoryTheory.Obj

/-- Sections of the pullback of a monoid object along `t` are points of the original monoid
object over `t`, compatibly with multiplication. Both directions are characterized by the first
projection in `sectionsMulEquivOfIsPullback_apply_left` and
`sectionsMulEquivOfIsPullback_symm_apply_left_comp`. -/
noncomputable abbrev sectionsMulEquivPullback (t : S' ⟶ S) (G : Over S) [MonObj G] :
    (𝟙_ (Over S') ⟶ (Over.pullback t).obj G) ≃* (Over.mk t ⟶ G) :=
  -- `IsPullback.of_hasPullback` is about `pullback G.hom t` and `pullback.snd G.hom t`. These are
  -- the source and the structure morphism of `(Over.pullback t).obj G` by definition
  -- (`Over.pullback_obj_left`, `Over.pullback_obj_hom`).
  sectionsMulEquivOfIsPullback (.of_hasPullback G.hom t) (mul_left_pullback_fst t G)

end CategoryTheory.Over
