/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.GroupSpace.Presheaf
public import TauCeti.AlgebraicGeometry.Stack.AutomorphismGroupSpace

/-!
# The automorphism group of an object of a stack as a group algebraic space

Let `X` be a stack in groupoids over schemes whose diagonal is representable by algebraic spaces,
and `x` an object of `X` over a scheme `T`, for instance a field-valued point. The automorphism
group space `G_x` of `x` (`StackInGroupoids.automorphismGroupSpace x`) is a group algebraic space
over `T` (`automorphismGroupSpace.groupSpace x h`), whose points with values in `f : U ⟶ T` are the
automorphisms of `f^* x`. The group law is composition: `g * g' = g ∘ g'`.

The group algebraic space `G_x` is compatible with base change in `T`, functorial for morphisms of
stacks, and invariant under isomorphisms of `x`, which act by conjugation.

Homomorphisms of group algebraic spaces over `T` are morphisms of the underlying group objects
`Groups.GroupSpace.toGrp` over `h_T`.

## Main declarations

All are in the namespace `TauCeti.AlgebraicGeometry.StackInGroupoids.automorphismGroupSpace`.

* `groupSpace x h`: the group algebraic space `G_x` over `T`.
* `pointsMulEquiv x h f`: its group of points with values in `f : U ⟶ T` is `Aut (f^* x)`.
* `baseChangeIso x h q`: for `q : T' ⟶ T`, the group algebraic space `G_{q^* x}` is the base change
  of `G_x` along `q`. Its underlying isomorphism is the cartesian square of
  `automorphismGroupSpace.isPullback_baseChange`.
* `groupSpaceMap x hX hY f`: the homomorphism `G_x ⟶ G_{f x}` induced by a morphism of stacks
  `f : X ⟶ Y`. It is an isomorphism exactly when `f` induces an isomorphism of automorphism groups
  at `x` (`isIso_groupSpaceMap_iff`), for instance when `f` is a monomorphism.
  It is compatible with base change (`groupSpaceMap_comp_baseChangeIso_hom`).
* `groupSpaceIso h e`: the isomorphism `G_x ≅ G_y`, conjugation by an isomorphism `e : x ≅ y`. It
  respects identities, inverses and composition.
* `isIso_toUnit_groupSpace_iff`: `G_x` is the trivial group algebraic space exactly when its
  structure morphism is an isomorphism.

## References

* [Stacks Project, Definition 101.5.3](https://stacks.math.columbia.edu/tag/06PP)
* Stacks Project, Morphisms of Stacks, Section 101.19
-/

public noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.automorphismGroupSpace

open _root_.AlgebraicGeometry Groups

universe u

variable {X Y Z : StackInGroupoids.{u}} {T T' : Scheme.{u}}
  (x : X.toSchPseudofunctor.obj (.mk (op T))) (h : IsRepresentableBySpaces (diagonal X))

/-- **The automorphism group of an object of a stack as a group algebraic space.** If the diagonal
of `X` is representable by algebraic spaces, then the automorphism group space `G_x` of an object
`x` of `X` over `T` is a group algebraic space over `T`, with the composition of automorphisms as
group law. For `T` the spectrum of a field this is the automorphism group algebraic space of the
point `x` (Stacks, Section 101.19). -/
-- Exposed so that the statements below about sections and underlying morphisms of `G_x` see its
-- underlying presheaf.
@[expose]
def groupSpace : GroupSpace T :=
  .ofPresheaf (X.toSchPseudofunctor.automorphismPresheaf x)
    (isAlgebraicSpaceOver_automorphismPresheafOfSets x h)

/-- The presheaf over `h_T` underlying the group algebraic space `G_x` is the automorphism group
space with its structure morphism. -/
lemma groupSpace_obj : (groupSpace x h).obj = Over.mk (toBase x).hom :=
  rfl

/-- The group object over `h_T` underlying `G_x` is the one attached to the presheaf of groups
`(f : U ⟶ T) ↦ Aut (f^* x)`. -/
lemma toGrp_groupSpace : (groupSpace x h).toGrp =
    (Over.sigmaGrp T).obj (X.toSchPseudofunctor.automorphismPresheaf x) :=
  rfl

/-! ### Points -/

section Points

variable {U : Scheme.{u}} (f : U ⟶ T)

/-- **The points of the group algebraic space `G_x`** with values in a scheme `f : U ⟶ T` over `T`
form the group of automorphisms of `f^* x`. -/
def pointsMulEquiv : ((Over.post yoneda).obj (Over.mk f) ⟶ (groupSpace x h).obj) ≃*
    Aut ((X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) :=
  Over.sigmaPointsMulEquiv _ (Over.mk f)

/-- The point attached to an automorphism `a` of `f^* x` sends the universal section to the section
`(f, a)` of `G_x`. -/
lemma groupSpace_left_app_id (g : (Over.post yoneda).obj (Over.mk f) ⟶ (groupSpace x h).obj) :
    g.left.app (op U) (𝟙 U) = ⟨f, pointsMulEquiv x h f g⟩ :=
  -- `pointsMulEquiv` is `Over.sigmaPointsMulEquiv` for the presheaf of automorphism groups.
  (Over.sigmaOver_left_app_id (Y := Over.mk f) g).trans
    (congrArg (Sigma.mk f) (Over.sigmaPointsMulEquiv_apply (Y := Over.mk f) g).symm)

/-- The product of two points of `G_x` is the composite of the corresponding automorphisms: the
automorphism attached to `g * g'` is that of `g'` followed by that of `g`. -/
lemma pointsMulEquiv_mul_hom
    (g g' : (Over.post yoneda).obj (Over.mk f) ⟶ (groupSpace x h).obj) :
    (pointsMulEquiv x h f (g * g')).asIso.hom =
      (pointsMulEquiv x h f g').asIso.hom ≫ (pointsMulEquiv x h f g).asIso.hom := by
  rw [map_mul, Aut.mul_asIso, Iso.trans_hom]

/-- Restricting a point of `G_x` along `k : V ⟶ U` pulls back the corresponding automorphism. -/
@[simp↓]
lemma pointsMulEquiv_comp {V : Scheme.{u}} (k : V ⟶ U)
    (g : (Over.post yoneda).obj (Over.mk f) ⟶ (groupSpace x h).obj) :
    pointsMulEquiv x h (k ≫ f)
        ((Over.post yoneda).map (Over.homMk k rfl : Over.mk (k ≫ f) ⟶ Over.mk f) ≫ g) =
      (X.toSchPseudofunctor.automorphismPresheaf x).map
        (Over.homMk k rfl : Over.mk (k ≫ f) ⟶ Over.mk f).op (pointsMulEquiv x h f g) :=
  -- `pointsMulEquiv` is `Over.sigmaPointsMulEquiv` for the presheaf of automorphism groups.
  Over.sigmaPointsMulEquiv_comp _ g

end Points

/-! ### Base change -/

section BaseChange

variable (q : T' ⟶ T)

/-- **Base change of the automorphism group.** For `q : T' ⟶ T`, the group algebraic space
`G_{q^* x}` over `T'` is the base change `G_x ×_T T'` of the group algebraic space `G_x`. For an
extension of fields this is Stacks, Section 101.19. -/
def baseChangeIso :
    (groupSpace ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h).toGrp ≅
      ((groupSpace x h).baseChange q).toGrp :=
  (Over.sigmaGrp T').mapIso (X.toSchPseudofunctor.overMapCompAutomorphismPresheafIso x q).symm ≪≫
    Over.sigmaGrpRestrictIso _ q

/-- The projection of the base change of `G_x` to `G_x`, read through `baseChangeIso x h q`, is the
morphism `automorphismGroupSpace.baseChange x q`. So `baseChangeIso x h q` is the comparison with
the fibre product given by `automorphismGroupSpace.isPullback_baseChange`. -/
@[reassoc]
lemma baseChangeIso_hom_left_fst :
    (baseChangeIso x h q).hom.hom.hom.left ≫ pullback.fst (toBase x).hom (yoneda.map q) =
      (baseChange x q).hom := by
  let P := X.toSchPseudofunctor.automorphismPresheaf x
  let φ := Functor.whiskerRight
    (X.toSchPseudofunctor.overMapCompAutomorphismPresheafIso x q).inv (forget GrpCat)
  have h' : (Over.sigmaPresheafMap φ ≫ (Over.sigmaGrpRestrictIso P q).hom.hom.hom.left) ≫
      pullback.fst (Over.sigmaPresheafFst (P ⋙ forget GrpCat)) (yoneda.map q) =
        Over.sigmaPresheafMap φ ≫ Over.sigmaPresheafRestrict q (P ⋙ forget GrpCat) :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.sigmaGrpRestrictIso_hom_left_fst P q))
  -- By definition, `baseChangeIso` is the image of `overMapCompAutomorphismPresheafIso` under
  -- `Over.sigmaGrp T'` followed by `Over.sigmaGrpRestrictIso`, so `h'` computes the left-hand side.
  exact h'.trans (baseChange_hom x q).symm

end BaseChange

/-! ### Functoriality -/

section Functoriality

variable (hY : IsRepresentableBySpaces (diagonal Y)) (hZ : IsRepresentableBySpaces (diagonal Z))
  (f : X.Hom Y) (g : Y.Hom Z)

/-- **The homomorphism of automorphism groups induced by a morphism of stacks.** A morphism
`f : X ⟶ Y` induces a homomorphism `G_x ⟶ G_{f x}` of group algebraic spaces over `T`, sending an
automorphism `a` of a pullback of `x` to `f a`. -/
def groupSpaceMap : (groupSpace x h).toGrp ⟶
    (groupSpace ((f.app (.mk (op T))).toFunctor.obj x) hY).toGrp :=
  (Over.sigmaGrp T).map (Pseudofunctor.StrongTrans.automorphismPresheafMap f x)

lemma groupSpaceMap_def : groupSpaceMap x h hY f =
    (Over.sigmaGrp T).map (Pseudofunctor.StrongTrans.automorphismPresheafMap f x) :=
  (rfl)

/-- On points, `groupSpaceMap` is the action of `f` on automorphisms of `k^* x`. -/
@[simp↓]
lemma pointsMulEquiv_comp_groupSpaceMap {U : Scheme.{u}} (k : U ⟶ T)
    (p : (Over.post yoneda).obj (Over.mk k) ⟶ (groupSpace x h).obj) :
    pointsMulEquiv _ hY k (p ≫ (groupSpaceMap x h hY f).hom.hom) =
      (Pseudofunctor.StrongTrans.automorphismPresheafMap f x).app (op (Over.mk k))
        (pointsMulEquiv x h k p) := by
  rw [groupSpaceMap_def]
  -- `pointsMulEquiv` is `Over.sigmaPointsMulEquiv` for the presheaves of automorphism groups.
  exact Over.sigmaPointsMulEquiv_comp_map _ p

/-- **Isomorphisms of automorphism groups.** The homomorphism `G_x ⟶ G_{f x}` of group algebraic
spaces is an isomorphism exactly when `f` induces an isomorphism of automorphism groups at `x`. -/
theorem isIso_groupSpaceMap_iff :
    IsIso (groupSpaceMap x h hY f) ↔ f.InducesIsoOnAutomorphismGroups x := by
  rw [groupSpaceMap_def, Hom.inducesIsoOnAutomorphismGroups_iff]
  -- The source and target `(groupSpace _ _).toGrp` are values of `Over.sigmaGrp T` by definition
  -- (`toGrp_groupSpace`).
  exact isIso_iff_of_reflects_iso _ (Over.sigmaGrp T)

/-- The identity of a stack induces the identity of the automorphism groups. -/
@[simp]
lemma groupSpaceMap_id :
    groupSpaceMap x h h (𝟙 X.toSchPseudofunctor : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor) =
      𝟙 (groupSpace x h).toGrp := by
  rw [groupSpaceMap_def]
  -- `(groupSpace x h).toGrp` is a value of `Over.sigmaGrp T` by definition (`toGrp_groupSpace`).
  exact (congrArg (Over.sigmaGrp T).map
    (Pseudofunctor.StrongTrans.automorphismPresheafMap_id x)).trans ((Over.sigmaGrp T).map_id _)

/-- A composite of morphisms of stacks induces the composite of the homomorphisms of automorphism
groups. -/
lemma groupSpaceMap_comp : groupSpaceMap x h hZ (Pseudofunctor.StrongTrans.vcomp f g) =
    groupSpaceMap x h hY f ≫ groupSpaceMap ((f.app (.mk (op T))).toFunctor.obj x) hY hZ g := by
  rw [groupSpaceMap_def, groupSpaceMap_def, groupSpaceMap_def]
  -- The composite is formed at `(groupSpace _ hY).toGrp`, which is a value of `Over.sigmaGrp T` by
  -- definition (`toGrp_groupSpace`).
  exact (congrArg (Over.sigmaGrp T).map
    (Pseudofunctor.StrongTrans.automorphismPresheafMap_comp f g x)).trans
      ((Over.sigmaGrp T).map_comp _ _)

end Functoriality

/-! ### Isomorphic objects -/

section Iso

variable {x} {y z : X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) (e' : y ≅ z)

/-- **Isomorphic objects have isomorphic automorphism groups.** An isomorphism `e : x ≅ y` induces
the isomorphism `G_x ≅ G_y` of group algebraic spaces which sends an automorphism `a` of `f^* x` to
its conjugate by `f^* e`. -/
def groupSpaceIso : (groupSpace x h).toGrp ≅ (groupSpace y h).toGrp :=
  (Over.sigmaGrp T).mapIso (X.toSchPseudofunctor.automorphismPresheafIso e)

lemma groupSpaceIso_def : groupSpaceIso h e =
    (Over.sigmaGrp T).mapIso (X.toSchPseudofunctor.automorphismPresheafIso e) :=
  (rfl)

/-- On points, `groupSpaceIso h e` is conjugation by the pullback of `e`. -/
@[simp↓]
lemma pointsMulEquiv_comp_groupSpaceIso_hom {U : Scheme.{u}} (f : U ⟶ T)
    (p : (Over.post yoneda).obj (Over.mk f) ⟶ (groupSpace x h).obj) :
    (pointsMulEquiv y h f (p ≫ (groupSpaceIso h e).hom.hom.hom)).asIso.hom =
      (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map e.inv ≫
        (pointsMulEquiv x h f p).asIso.hom ≫
          (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map e.hom := by
  have h' : pointsMulEquiv y h f (p ≫ (groupSpaceIso h e).hom.hom.hom) =
      (X.toSchPseudofunctor.automorphismPresheafIso e).hom.app (op (Over.mk f))
        (pointsMulEquiv x h f p) := by
    rw [groupSpaceIso_def, Functor.mapIso_hom]
    -- `pointsMulEquiv` is `Over.sigmaPointsMulEquiv` for the presheaf of automorphism groups.
    exact Over.sigmaPointsMulEquiv_comp_map _ p
  rw [h']
  exact X.toSchPseudofunctor.automorphismPresheafIso_hom_app_hom e (op (Over.mk f)) _

/-- Conjugation by the identity of `x` is the identity of `G_x`. -/
@[simp]
lemma groupSpaceIso_refl : groupSpaceIso h (.refl x) = .refl _ := by
  rw [groupSpaceIso_def, X.toSchPseudofunctor.automorphismPresheafIso_refl]
  -- `(groupSpace x h).toGrp` is a value of `Over.sigmaGrp T` by definition (`toGrp_groupSpace`).
  exact (Over.sigmaGrp T).mapIso_refl _

/-- Conjugation by the inverse of `e` is the inverse of conjugation by `e`. -/
@[simp]
lemma groupSpaceIso_symm : groupSpaceIso h e.symm = (groupSpaceIso h e).symm := by
  rw [groupSpaceIso_def, groupSpaceIso_def, X.toSchPseudofunctor.automorphismPresheafIso_symm]
  -- `(groupSpace _ h).toGrp` is a value of `Over.sigmaGrp T` by definition (`toGrp_groupSpace`).
  exact (Over.sigmaGrp T).mapIso_symm _

/-- Conjugation by a composite of isomorphisms is the composite of the conjugations. -/
lemma groupSpaceIso_trans :
    groupSpaceIso h (e ≪≫ e') = groupSpaceIso h e ≪≫ groupSpaceIso h e' := by
  rw [groupSpaceIso_def, groupSpaceIso_def, groupSpaceIso_def,
    X.toSchPseudofunctor.automorphismPresheafIso_trans]
  -- The composite is formed at `(groupSpace y h).toGrp`, which is a value of `Over.sigmaGrp T` by
  -- definition (`toGrp_groupSpace`).
  exact (Over.sigmaGrp T).mapIso_trans _ _

/-- The homomorphism of automorphism groups induced by a morphism of stacks `f` is natural in the
object: conjugation by `e` and by `f e` intertwine the homomorphisms at `x` and at `y`. -/
lemma groupSpaceIso_hom_comp_groupSpaceMap (hY : IsRepresentableBySpaces (diagonal Y))
    (f : X.Hom Y) :
    (groupSpaceIso h e).hom ≫ groupSpaceMap y h hY f =
      groupSpaceMap x h hY f ≫
        (groupSpaceIso hY ((f.app (.mk (op T))).toFunctor.mapIso e)).hom := by
  rw [groupSpaceMap_def, groupSpaceMap_def, groupSpaceIso_def, groupSpaceIso_def,
    Functor.mapIso_hom, Functor.mapIso_hom]
  -- The composites are formed at objects `(groupSpace _ _).toGrp`, which are values of
  -- `Over.sigmaGrp T` by definition (`toGrp_groupSpace`).
  exact ((Over.sigmaGrp T).map_comp _ _).symm.trans
    ((congrArg (Over.sigmaGrp T).map
      (Pseudofunctor.StrongTrans.automorphismPresheafIso_hom_naturality f e)).trans
        ((Over.sigmaGrp T).map_comp _ _))

/-- **The homomorphism of automorphism groups is compatible with base change.** For `q : T' ⟶ T`,
the homomorphism `G_{q^* x} ⟶ G_{f (q^* x)}` is the base change of `G_x ⟶ G_{f x}`, through the
isomorphisms `baseChangeIso` and the identification `f (q^* x) ≅ q^* (f x)`. -/
lemma groupSpaceMap_comp_baseChangeIso_hom (hY : IsRepresentableBySpaces (diagonal Y))
    (f : X.Hom Y) (q : T' ⟶ T) :
    groupSpaceMap ((X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj x) h hY f ≫
        (groupSpaceIso hY
          (Pseudofunctor.StrongTrans.naturalityObjIso f q.op.toLoc x)).hom ≫
          (baseChangeIso ((f.app (.mk (op T))).toFunctor.obj x) hY q).hom =
      (baseChangeIso x h q).hom ≫
        (Over.pullback (yoneda.map q)).mapGrp.map (groupSpaceMap x h hY f) := by
  let F := X.toSchPseudofunctor
  let G := Y.toSchPseudofunctor
  let m := Pseudofunctor.StrongTrans.automorphismPresheafMap f x
  let m' := Pseudofunctor.StrongTrans.automorphismPresheafMap f
    ((F.map q.op.toLoc).toFunctor.obj x)
  let c := (G.automorphismPresheafIso
    (Pseudofunctor.StrongTrans.naturalityObjIso f q.op.toLoc x)).hom
  let eX := F.overMapCompAutomorphismPresheafIso x q
  let eY := G.overMapCompAutomorphismPresheafIso ((f.app (.mk (op T))).toFunctor.obj x) q
  have h₁ : m' ≫ c ≫ eY.inv = eX.inv ≫ Functor.whiskerLeft (Over.map q).op m := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc]
    exact Pseudofunctor.StrongTrans.overMapCompAutomorphismPresheafIso_hom_naturality x q f
  have h₂ : (Over.sigmaGrp T').map m' ≫ (Over.sigmaGrp T').map c ≫ (Over.sigmaGrp T').map eY.inv =
      (Over.sigmaGrp T').map eX.inv ≫
        (Over.sigmaGrp T').map (Functor.whiskerLeft (Over.map q).op m) := by
    rw [← Functor.map_comp, ← Functor.map_comp, h₁, Functor.map_comp]
  have h₃ := Over.sigmaGrpRestrictIso_hom_naturality q m
  rw [groupSpaceMap_def, groupSpaceMap_def, groupSpaceIso_def, baseChangeIso, baseChangeIso]
  -- The composites are still formed between the objects `(groupSpace _ _).toGrp`, which are the
  -- values of `Over.sigmaGrp T'` only by definition (`toGrp_groupSpace`). So `rw` cannot match
  -- `Iso.trans_hom` or `Category.assoc` here, and the two squares are composed as terms.
  exact ((reassoc_of% h₂) _).trans ((congrArg (_ ≫ ·) h₃).trans (Category.assoc _ _ _).symm)

end Iso

/-! ### Trivial automorphism groups -/

/-- The homomorphism from `G_x` to the trivial group algebraic space over `T` is an isomorphism
exactly when the structure morphism of `G_x` is, that is, when no pullback of `x` has a nontrivial
automorphism (`automorphismGroupSpace.isIso_toBase_iff`). -/
theorem isIso_toUnit_groupSpace_iff :
    IsIso (toUnit (groupSpace x h).obj) ↔ IsIso (toBase x) := by
  rw [← ObjectProperty.isIso_hom_iff, ← isIso_iff_of_reflects_iso _ (Over.forget _),
    Over.forget_map, Over.toUnit_left, groupSpace_obj]
  simp

end TauCeti.AlgebraicGeometry.StackInGroupoids.automorphismGroupSpace
