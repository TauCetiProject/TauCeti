/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.GroupSpace.Basic
public import TauCeti.CategoryTheory.Sites.GroupoidObject.RelativeAction

import TauCeti.CategoryTheory.Comma.Over.Pullback
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Groupoids in algebraic spaces and their stabilizers

A *groupoid in algebraic spaces* over a presheaf `B` on schemes, for instance over an algebraic
space, consists of algebraic spaces `X` and `R`, a morphism `X ⟶ B`, and morphisms
`s, t : R ⟶ X`, `c : R ×_{t, X, s} R ⟶ R`, `e : X ⟶ R` and `i : R ⟶ R` over `B` which make
`(X(T), R(T))` a groupoid for every scheme `T` (Stacks, Definition 78.11.1 (043W)). The structure
morphisms are those of `TauCeti.CategoryTheory.GroupoidObject`; in particular the identity and the
inverse are data. The composite `c f g` is `f` followed by `g`.

The *stabilizer* of such a groupoid is the presheaf of arrows `r` with `s r = t r`, over `X`
(Stacks, Definition 78.16.2 (0448)). It is an algebraic space and a group object over `X`. Its base
change along a point `x : T ⟶ X` with values in a scheme `T`, for instance the spectrum of a field,
is a group algebraic space over `T`, the *stabilizer of `x`*.

## Main declarations

* `TauCeti.AlgebraicGeometry.Groups.Groupoid B`: groupoids in algebraic spaces over `B`.
* `TauCeti.AlgebraicGeometry.Groups.Groupoid.discrete`,
  `TauCeti.AlgebraicGeometry.Groups.Groupoid.ofAction`,
  `TauCeti.AlgebraicGeometry.Groups.Groupoid.ofEquivRel`,
  `TauCeti.AlgebraicGeometry.Groups.Groupoid.restrict`,
  `TauCeti.AlgebraicGeometry.Groups.Groupoid.baseChange`: the discrete groupoid of an algebraic
  space, the action groupoid of a group algebraic space, the groupoid of an equivalence relation,
  the restriction along a morphism to the space of objects, and the base change.
  `TauCeti.AlgebraicGeometry.Groups.Groupoid.ofSchemeEquivRel` is the case of an equivalence
  relation on a scheme.
* `TauCeti.AlgebraicGeometry.Groups.Groupoid.isAlgebraicSpace_stabilizer`: the stabilizer is an
  algebraic space.
* `TauCeti.AlgebraicGeometry.Groups.Groupoid.stabilizerAt G x`: the stabilizer of a point `x`, a
  group algebraic space, with `TauCeti.AlgebraicGeometry.Groups.Groupoid.stabilizerAtPointsEquiv`
  for its points and `TauCeti.AlgebraicGeometry.Groups.Groupoid.stabilizerAtPointsEquiv_mul_app`
  for their products.
* `TauCeti.AlgebraicGeometry.Groups.Groupoid.free_iff_stabilizer_trivial`: an action is free if and
  only if the stabilizer of its action groupoid is trivial.
* `TauCeti.AlgebraicGeometry.Groups.Groupoid.isIso_stabilizer_ofEquivRel_hom`: the stabilizer of the
  groupoid of an equivalence relation is trivial.

## References

* [Stacks Project, Definition 78.11.1](https://stacks.math.columbia.edu/tag/043W)
* [Stacks Project, Definition 78.16.2](https://stacks.math.columbia.edu/tag/0448)
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry.Groups

open Spaces _root_.AlgebraicGeometry TauCeti.CategoryTheory

/-- A *groupoid in algebraic spaces* over a presheaf `B`: a groupoid object `(X, R)` of the category
of presheaves on schemes whose presheaves of objects and of arrows are algebraic spaces, and a
morphism `X ⟶ B` whose composites with the source and the target agree (Stacks, Definition 78.11.1
(043W)). -/
structure Groupoid (B : SchemePresheaf.{u}) extends GroupoidObject.{u} Scheme.{u} where
  /-- The objects form an algebraic space. -/
  isSpace_X : IsAlgebraicSpace X
  /-- The arrows form an algebraic space. -/
  isSpace_R : IsAlgebraicSpace R
  /-- The morphism from the space of objects to the base. -/
  toBase : X ⟶ B
  /-- The source and the target are morphisms over the base. -/
  s_toBase : s ≫ toBase = t ≫ toBase

namespace Groupoid

/-! ### Constructions -/

section Constructions

variable {B : SchemePresheaf.{u}}

/-- The *discrete groupoid* of an algebraic space `X` over `B`, whose arrows are the identities. -/
@[expose, simps! toGroupoidObject toBase]
def discrete {X : SchemePresheaf.{u}} (hX : IsAlgebraicSpace X) (π : X ⟶ B) : Groupoid B where
  toGroupoidObject := .discrete X
  isSpace_X := hX
  isSpace_R := hX
  toBase := π
  s_toBase := rfl

/-- The *action groupoid* of an action of a group algebraic space `G` over `S` on an algebraic space
`X` over `S`: its arrows are the points `(g, x)` of `G ×_S X`, from `x` to `g • x`. -/
@[expose, simps! toGroupoidObject toBase]
noncomputable def ofAction {S : Scheme.{u}} (G : GroupSpace S) (X : Over (yoneda.obj S))
    [ModObj G.obj X] (hX : IsAlgebraicSpace X.left) : Groupoid (yoneda.obj S) where
  toGroupoidObject := .ofModObj G.obj X
  isSpace_X := hX
  -- `(G.obj ⊗ X).left` is `pullback G.obj.hom X.hom`, by definition (`Over.tensorObj_left`)
  isSpace_R := isAlgebraicSpace_pullback G.isSpace hX (IsAlgebraicSpace.yoneda_obj S).isSheaf
    (IsAlgebraicSpace.yoneda_obj S).representableDiagonal G.obj.hom X.hom
  toBase := X.hom
  s_toBase := (Over.w (snd G.obj X)).trans (Over.w (act G X)).symm

/-- The groupoid of an equivalence relation `(t, s) : R ⟶ X × X` on an algebraic space `X` over `B`,
where `R` is an algebraic space. A point `r` of `R` is an arrow from `s r` to `t r`. For an
equivalence relation on a scheme, for instance an étale one
(`Spaces.EtaleEquivRel.isEquivalenceRelation`), see `ofSchemeEquivRel`. -/
@[expose, simps! toGroupoidObject toBase]
noncomputable def ofEquivRel {R X : SchemePresheaf.{u}} (hR : IsAlgebraicSpace R)
    (hX : IsAlgebraicSpace X) {s t : R ⟶ X} (h : IsEquivalenceRelation t s) (π : X ⟶ B)
    (hπ : s ≫ π = t ≫ π) : Groupoid B where
  toGroupoidObject := .ofIsEquivalenceRelation h
  isSpace_X := hX
  isSpace_R := hR
  toBase := π
  s_toBase := hπ

/-- The groupoid of an equivalence relation `(t, s) : R ⟶ U × U` on a scheme `U` over `B`, for
instance of an étale equivalence relation (`Spaces.EtaleEquivRel.isEquivalenceRelation`). -/
noncomputable abbrev ofSchemeEquivRel {R U : Scheme.{u}} {s t : R ⟶ U}
    (h : IsEquivalenceRelation t s) (π : yoneda.obj U ⟶ B)
    (hπ : yoneda.map s ≫ π = yoneda.map t ≫ π) : Groupoid B :=
  ofEquivRel (.yoneda_obj R) (.yoneda_obj U) h.yoneda_map π hπ

/-- The *restriction* of a groupoid in algebraic spaces along a morphism `g : X' ⟶ X` of algebraic
spaces. Its space of arrows is `R ×_{X × X} (X' × X')`
(`GroupoidObject.isRestriction_restrictHom`). -/
@[expose, simps! toGroupoidObject toBase]
def restrict (G : Groupoid B) {X' : SchemePresheaf.{u}} (hX' : IsAlgebraicSpace X')
    (g : X' ⟶ G.X) : Groupoid B where
  toGroupoidObject := G.toGroupoidObject.restrict g
  isSpace_X := hX'
  isSpace_R := by
    exact isAlgebraicSpace_of_isPullback
      ((G.restrictHom g).isRestriction_iff_isPullback.1 (G.isRestriction_restrictHom g)) G.isSpace_R
      (hX'.tensorObj hX') (G.isSpace_X.tensorObj G.isSpace_X).isSheaf
      (G.isSpace_X.tensorObj G.isSpace_X).representableDiagonal
  toBase := g ≫ G.toBase
  s_toBase := by exact (G.restrictHom g).s_comp_homX_comp G.toBase G.s_toBase

/-- The *base change* of a groupoid in algebraic spaces over `B` along a morphism `f : B' ⟶ B` from
an algebraic space: the groupoid `(X ×_B B', R ×_B B')` over `B'`. The base `B` only needs to be an
fppf sheaf with representable diagonal, for instance an algebraic space. -/
@[expose, simps! toGroupoidObject toBase]
noncomputable def baseChange (G : Groupoid B) (hB : Presheaf.IsSheaf Scheme.fppfTopology B)
    (hΔ : RepresentableDiagonal B) {B' : SchemePresheaf.{u}} (hB' : IsAlgebraicSpace B')
    (f : B' ⟶ B) : Groupoid B' where
  toGroupoidObject := G.toGroupoidObject.baseChange G.toBase G.s_toBase f
  isSpace_X := by
    exact isAlgebraicSpace_of_isPullback (G.isPullback_baseChange_X G.toBase G.s_toBase f)
      G.isSpace_X hB' hB hΔ
  isSpace_R := by
    exact isAlgebraicSpace_of_isPullback (G.isPullback_baseChange_R G.toBase G.s_toBase f)
      G.isSpace_R hB' hB hΔ
  toBase := pullback.snd G.toBase f
  s_toBase := G.baseChange_s_comp_snd G.toBase G.s_toBase f

end Constructions

/-! ### Stabilizers -/

section Stabilizer

variable {B : SchemePresheaf.{u}} (G : Groupoid B)

/-- **The stabilizer of a groupoid in algebraic spaces is an algebraic space.** It is a group object
over the space of objects by `GroupoidObject.grpObjStabilizer`. -/
theorem isAlgebraicSpace_stabilizer : IsAlgebraicSpace G.stabilizer.left :=
  isAlgebraicSpace_of_isPullback G.isPullback_stabilizer G.isSpace_R G.isSpace_X
    (G.isSpace_X.tensorObj G.isSpace_X).isSheaf
    (G.isSpace_X.tensorObj G.isSpace_X).representableDiagonal

open scoped Obj in
/-- The *stabilizer of a point* `x : T ⟶ X` with values in a scheme `T`, for instance in the
spectrum of a field: the group algebraic space over `T` which is the base change along `x` of the
stabilizer of `G`. -/
@[expose, simps obj]
noncomputable def stabilizerAt {T : Scheme.{u}} (x : yoneda.obj T ⟶ G.X) : GroupSpace T where
  obj := (Over.pullback x).obj G.stabilizer
  isSpace := isAlgebraicSpace_pullback G.isAlgebraicSpace_stabilizer (.yoneda_obj T)
    G.isSpace_X.isSheaf G.isSpace_X.representableDiagonal G.stabilizer.hom x
  grp := Functor.grpObjObj

/-- **Points of the stabilizer of `x`**: for a morphism of schemes `h : T' ⟶ T`, the points of the
stabilizer of `x : T ⟶ X` with values in `T'` over `T` are the arrows `r` of `G` over `T'` whose
source and target are the restriction of `x` along `h`. -/
noncomputable def stabilizerAtPointsEquiv {T T' : Scheme.{u}} (x : yoneda.obj T ⟶ G.X)
    (h : T' ⟶ T) : (Over.mk (yoneda.map h) ⟶ (G.stabilizerAt x).obj) ≃
      {r : yoneda.obj T' ⟶ G.R // r ≫ G.s = yoneda.map h ≫ x ∧ r ≫ G.t = yoneda.map h ≫ x} :=
  ((Over.mapPullbackAdj x).homEquiv (Over.mk (yoneda.map h)) G.stabilizer).symm.trans
    (G.stabilizerHomEquiv (yoneda.map h ≫ x))

/-- The arrow defined by a point of the stabilizer of `x` is its image under the projection to the
stabilizer of `G`. -/
@[simp]
lemma stabilizerAtPointsEquiv_apply_coe {T T' : Scheme.{u}} (x : yoneda.obj T ⟶ G.X) (h : T' ⟶ T)
    (φ : Over.mk (yoneda.map h) ⟶ (G.stabilizerAt x).obj) :
    (G.stabilizerAtPointsEquiv x h φ).val =
      φ.left ≫ pullback.fst G.stabilizer.hom x ≫ G.stabilizerι := by
  exact (GroupoidObject.stabilizerHomEquiv_apply_coe _ _ _).trans
    ((congrArg (· ≫ G.stabilizerι) (Over.mapPullbackAdj_homEquiv_symm_left x _ _ φ)).trans
      (Category.assoc _ _ _))

/-- The point of the stabilizer of `x` defined by an arrow `r` projects to `r`. -/
@[simp]
lemma stabilizerAtPointsEquiv_symm_apply_left_comp {T T' : Scheme.{u}} (x : yoneda.obj T ⟶ G.X)
    (h : T' ⟶ T)
    (r : {r : yoneda.obj T' ⟶ G.R // r ≫ G.s = yoneda.map h ≫ x ∧ r ≫ G.t = yoneda.map h ≫ x}) :
    ((G.stabilizerAtPointsEquiv x h).symm r).left ≫ pullback.fst G.stabilizer.hom x ≫
      G.stabilizerι = r.val := by
  rw [← stabilizerAtPointsEquiv_apply_coe, Equiv.apply_symm_apply]

open scoped MonObj Obj

/-- **The group law of the stabilizer of `x` on points**: the arrow of `φ * ψ` is the arrow of `ψ`
followed by the arrow of `φ`. It is stated on the sections `y` of `h_{T'}`. -/
lemma stabilizerAtPointsEquiv_mul_app {T T' : Scheme.{u}} (x : yoneda.obj T ⟶ G.X) (h : T' ⟶ T)
    (φ ψ : Over.mk (yoneda.map h) ⟶ (G.stabilizerAt x).obj) {U : Scheme.{u}ᵒᵖ}
    (y : (yoneda.obj T').obj U) :
    (G.stabilizerAtPointsEquiv x h (φ * ψ)).val.app U y =
      G.c ((G.stabilizerAtPointsEquiv x h ψ).val.app U y)
        ((G.stabilizerAtPointsEquiv x h φ).val.app U y)
        (congr($((G.stabilizerAtPointsEquiv x h ψ).property.2).app U y).trans
          congr($((G.stabilizerAtPointsEquiv x h φ).property.1).app U y).symm) := by
  have e := (Over.mapPullbackAdj x).homEquiv_symm_mul (P := G.stabilizer) φ ψ
  exact (congr((G.stabilizerHomEquiv (yoneda.map h ≫ x) $e).val.app U y)).trans
    (GroupoidObject.stabilizerHomEquiv_mul_app _ _ _ y)

/-- The arrow of the unit point of the stabilizer of `x` is the identity of the restriction of
`x`. This is not a `simp` lemma because
`stabilizerAtPointsEquiv_apply_coe` rewrites its left-hand side. -/
lemma stabilizerAtPointsEquiv_one {T T' : Scheme.{u}} (x : yoneda.obj T ⟶ G.X) (h : T' ⟶ T) :
    (G.stabilizerAtPointsEquiv x h 1).val = (yoneda.map h ≫ x) ≫ G.e := by
  have e := (Over.mapPullbackAdj x).homEquiv_symm_one (T := Over.mk (yoneda.map h))
    (P := G.stabilizer)
  exact (congr((G.stabilizerHomEquiv (yoneda.map h ≫ x) $e).val)).trans
    (GroupoidObject.stabilizerHomEquiv_one _)

/-- The arrow of the inverse of a point of the stabilizer of `x` is the inverse of its arrow.
This is not a `simp` lemma because
`stabilizerAtPointsEquiv_apply_coe` rewrites its left-hand side. -/
lemma stabilizerAtPointsEquiv_inv {T T' : Scheme.{u}} (x : yoneda.obj T ⟶ G.X) (h : T' ⟶ T)
    (φ : Over.mk (yoneda.map h) ⟶ (G.stabilizerAt x).obj) :
    (G.stabilizerAtPointsEquiv x h φ⁻¹).val = (G.stabilizerAtPointsEquiv x h φ).val ≫ G.i := by
  have e := (Over.mapPullbackAdj x).homEquiv_symm_inv (G := G.stabilizer) φ
  exact (congr((G.stabilizerHomEquiv (yoneda.map h ≫ x) $e).val)).trans
    (GroupoidObject.stabilizerHomEquiv_inv _ _)

/-- The stabilizer of the groupoid of an equivalence relation is trivial. -/
theorem isIso_stabilizer_ofEquivRel_hom {R X : SchemePresheaf.{u}} (hR : IsAlgebraicSpace R)
    (hX : IsAlgebraicSpace X) {s t : R ⟶ X} (h : IsEquivalenceRelation t s) (π : X ⟶ B)
    (hπ : s ≫ π = t ≫ π) : IsIso (ofEquivRel hR hX h π hπ).stabilizer.hom :=
  GroupoidObject.isIso_stabilizer_ofIsEquivalenceRelation_hom h

/-- **An action of a group algebraic space is free if and only if the stabilizer of its action
groupoid is trivial**, that is, equal to the space of objects. -/
theorem free_iff_stabilizer_trivial {S : Scheme.{u}} (G : GroupSpace S) (X : Over (yoneda.obj S))
    [ModObj G.obj X] (hX : IsAlgebraicSpace X.left) :
    Action.IsFree G X ↔ IsIso (ofAction G X hX).stabilizer.hom :=
  GroupoidObject.isIso_stabilizer_ofModObj_hom_iff.symm

end Stabilizer

end Groupoid

end TauCeti.AlgebraicGeometry.Groups
