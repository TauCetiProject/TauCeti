/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Groupoid.Basic
public import TauCeti.AlgebraicGeometry.Stack.Representable.Diagonal
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Isom

import TauCeti.AlgebraicGeometry.Stack.Representable.Comp

/-!
# The groupoid of isomorphisms of a morphism from a sheaf to a stack

Let `x : U ⟶ X` be a morphism from an fppf sheaf `U`, for instance an algebraic space, to a stack in
groupoids `X` over schemes. The groupoid `(U, R)` of isomorphisms of `x` has as arrows over a scheme
`T` the isomorphisms `x a ≅ x b` for `a, b ∈ U(T)`, so `R` is the 2-fibre product `U ×_X U` (Stacks,
Lemma 94.16.1 (04T4)). It is the groupoid of the site-level construction
`TauCeti.CategoryTheory.GroupoidObject.isom`.

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isomGroupoid x`: the groupoid of isomorphisms of
  `x`. Its presheaf of arrows is a sheaf (`TauCeti.CategoryTheory.GroupoidObject.isom.isSheaf_R`),
  and if `x` is a section of a morphism `X ⟶ U`, then its source and target agree
  (`TauCeti.CategoryTheory.GroupoidObject.isom.s_eq_t`).
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isAlgebraicSpace_isomGroupoid_R`: the presheaf of
  arrows is an algebraic space if `U` is one and `x` is representable by algebraic spaces. This
  holds for every `x` if the diagonal of `X` is representable by algebraic spaces
  (`TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isAlgebraicSpace_isomGroupoid_R_of_diagonal`).
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isomGroupoidRepresentableBy`: the presheaf of
  objects of the groupoid of isomorphisms of a morphism from a scheme is represented by the scheme.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.coverObjIso`: for a morphism `x : V ⟶ X` from a
  scheme, the object of `X(V)` given by `V ⟶ [V/R] ⟶ X`, where `R` is `V ×_X V`, is isomorphic to
  the object given by `x`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.exists_etaleAtlas_isomGroupoid_R`: if `U` is a
  scheme and `x` is representable by algebraic spaces, then `U ×_X U` has an étale atlas by a scheme
  `R`, and its projections to `U` are morphisms of schemes.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isomGroupoidSpace`: the groupoid of isomorphisms
  of `x` as a groupoid in algebraic spaces, when `U` and `U ×_X U` are algebraic spaces.

## References

* [Stacks Project, Lemma 94.16.1](https://stacks.math.columbia.edu/tag/04T4)
* [Stacks Project, Lemma 94.16.2](https://stacks.math.columbia.edu/tag/04T5)
-/

public noncomputable section

open CategoryTheory Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.Hom

open _root_.AlgebraicGeometry TauCeti.CategoryTheory

universe u

variable {X : StackInGroupoids.{u}} {U : Sheaf Scheme.fppfTopology.{u} (Type u)}

/-- The groupoid `(U, Isom(x, x))` of isomorphisms of a morphism `x : U ⟶ X` from an fppf sheaf to a
stack in groupoids: its arrows from `a` to `b` are the isomorphisms `x a ≅ x b`. -/
abbrev isomGroupoid (x : (ofSheaf U).Hom X) : GroupoidObject.{u} Scheme.{u} :=
  GroupoidObject.isom.{u + 1} (P := U.obj) x

/-- **The space of isomorphisms is an algebraic space**: if `U` is an algebraic space and
`x : U ⟶ X` is representable by algebraic spaces, then the presheaf of arrows of the groupoid of
isomorphisms of `x`, which is `U ×_X U`, is an algebraic space. -/
theorem isAlgebraicSpace_isomGroupoid_R {x : (ofSheaf U).Hom X} (hx : IsRepresentableBySpaces x)
    (hU : Spaces.IsAlgebraicSpace U.obj) : Spaces.IsAlgebraicSpace (isomGroupoid x).R := by
  -- `x` is a strong transformation from the discrete pseudofunctor of `U.obj` by definition.
  let x' : ofPresheaf.{u + 1} U.obj ⟶ X.toSchPseudofunctor := x
  have hU' : IsRepresentableBySpace (ofPresheaf.{u + 1} (isomGroupoid x).X) :=
    (isRepresentableBySpace_ofPresheaf_iff _).2 hU
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :=
    GroupoidObject.isEquivalence_toTwoFiberProduct_app (GroupoidObject.isom.toStrongTrans x') S
  -- The 2-fibre product which compares with `R` is formed along `x''`, which is isomorphic to `x'`.
  let x'' : ofPresheaf.{u + 1} (isomGroupoid x).X ⟶ X.toSchPseudofunctor :=
    GroupoidObject.ofObjects (isomGroupoid x) ≫ GroupoidObject.isom.toStrongTrans x'
  have hx'' : IsRepresentableBySpace (Stack.twoFiberProduct.{u + 1, u} x'' x'') :=
    (isRepresentableBySpace_twoFiberProduct_iff_of_iso
      (GroupoidObject.isom.ofObjectsCompToStrongTransIso x') x'').2
        ((isRepresentableBySpace_iff_of_isEquivalence
          (Stack.twoFiberProduct.swap.{u + 1, u} x' x'')).2
            (hx.isRepresentableBySpace_twoFiberProduct hU' x''))
  exact (isRepresentableBySpace_ofPresheaf_iff _).1 ((isRepresentableBySpace_iff_of_isEquivalence
    (GroupoidObject.toTwoFiberProduct (GroupoidObject.isom.toStrongTrans x'))).2 hx'')

/-- If `U` is an algebraic space and the diagonal of `X` is representable by algebraic spaces, for
instance if `X` is an algebraic stack, then the presheaf of arrows of the groupoid of isomorphisms
of every `x : U ⟶ X` is an algebraic space. -/
theorem isAlgebraicSpace_isomGroupoid_R_of_diagonal (h : IsRepresentableBySpaces (diagonal X))
    (hU : Spaces.IsAlgebraicSpace U.obj) (x : (ofSheaf U).Hom X) :
    Spaces.IsAlgebraicSpace (isomGroupoid x).R :=
  isAlgebraicSpace_isomGroupoid_R
    (h.of_diagonal_of_isRepresentableBySpace ((isRepresentableBySpace_ofPresheaf_iff _).2 hU) x) hU

/-- **Schemes over the relation of an atlas.** If `a : U ⟶ X` is a morphism from a scheme which is
representable by algebraic spaces, for instance a smooth atlas, then `U ×_X U` has an étale atlas
`w : R ⟶ U ×_X U`, which is locally surjective for the fppf topology by
`Spaces.EtaleAtlas.isLocallySurjective`. The two projections to `U` are morphisms of schemes
`s, t : R ⟶ U`. -/
theorem exists_etaleAtlas_isomGroupoid_R {U : Scheme.{u}} {a : (ofScheme U).Hom X}
    (ha : IsRepresentableBySpaces a) :
    ∃ (R : Scheme.{u}) (s t : R ⟶ U) (w : yoneda.obj R ⟶ (isomGroupoid a).R),
      Spaces.EtaleAtlas w ∧ w ≫ (isomGroupoid a).s = yoneda.map s ∧
        w ≫ (isomGroupoid a).t = yoneda.map t := by
  obtain ⟨R, w, hw⟩ := (isAlgebraicSpace_isomGroupoid_R ha (.yoneda_obj U)).exists_etaleAtlas
  obtain ⟨s, hs⟩ := yoneda.map_surjective (w ≫ (isomGroupoid a).s)
  obtain ⟨t, ht⟩ := yoneda.map_surjective (w ≫ (isomGroupoid a).t)
  exact ⟨R, s, t, w, hw, hs.symm, ht.symm⟩

/-- **The groupoid in algebraic spaces of isomorphisms** of a morphism `x : U ⟶ X` from an algebraic
space to a stack in groupoids, when the space of arrows `U ×_X U` is an algebraic space, for
instance when `x` is representable by algebraic spaces (`isAlgebraicSpace_isomGroupoid_R`) or the
diagonal of `X` is (`isAlgebraicSpace_isomGroupoid_R_of_diagonal`) (Stacks, Lemma 94.16.1 (04T4)).
Stacks in groupoids over schemes are absolute, so its base is the final presheaf.

The body is exposed so that its presheaves of objects and of arrows are those of `isomGroupoid x`,
which the stabilizers of its points need. -/
@[expose, simps! toGroupoidObject toBase]
def isomGroupoidSpace (x : (ofSheaf U).Hom X) (hU : Spaces.IsAlgebraicSpace U.obj)
    (hR : Spaces.IsAlgebraicSpace (isomGroupoid x).R) :
    Groups.Groupoid (Limits.terminal SchemePresheaf.{u}) where
  toGroupoidObject := isomGroupoid x
  isSpace_X := hU
  isSpace_R := hR
  toBase := Limits.terminal.from _
  s_toBase := Limits.terminal.hom_ext _ _

/-- The pseudofunctor of the groupoid of isomorphisms of a morphism to a stack in groupoids is a
prestack. -/
-- Instance search does not find `GroupoidObject.isom.isPrestack_toPseudofunctor` here, because the
-- source of `x` is `ofPresheaf U.obj` only after unfolding `ofSheaf`.
instance isPrestack_toPseudofunctor_isomGroupoid (x : (ofSheaf U).Hom X) :
    (GroupoidObject.toPseudofunctor.{u + 1} (isomGroupoid x)).IsPrestack Scheme.fppfTopology :=
  GroupoidObject.isom.isPrestack_toPseudofunctor.{u + 1} (P := U.obj) x

/-- The pseudofunctor of the groupoid of isomorphisms of a morphism from the stack of a scheme is a
prestack. -/
-- The stack `ofScheme V` is by definition `ofSheaf (Scheme.fppfTopology.yoneda.obj V)`. Instance
-- search does not unfold it, so the instance for sheaves is supplied by name.
instance isPrestack_toPseudofunctor_isomGroupoid_ofScheme {V : Scheme.{u}}
    (x : (ofScheme V).Hom X) :
    (GroupoidObject.toPseudofunctor.{u + 1} (isomGroupoid x)).IsPrestack Scheme.fppfTopology :=
  isPrestack_toPseudofunctor_isomGroupoid (U := Scheme.fppfTopology.yoneda.obj V) x

/-- The presheaf of objects of the groupoid `V ×_X V ⇉ V` of a morphism from a scheme `V` is
represented by `V`. -/
@[expose]
def isomGroupoidRepresentableBy {V : Scheme.{u}} (y : (ofScheme V).Hom X) :
    (isomGroupoid y).X.RepresentableBy V :=
  Functor.RepresentableBy.yoneda V

/-- The section of the presheaf of objects given by `f : T ⟶ V` is `f`. -/
@[simp]
lemma isomGroupoidRepresentableBy_homEquiv {V : Scheme.{u}} (y : (ofScheme V).Hom X)
    {T : Scheme.{u}} (f : T ⟶ V) :
    (isomGroupoidRepresentableBy y).homEquiv f = f :=
  (rfl)

/-- The isomorphism between the image of the identity of `V` under `V ⟶ [V/R] ⟶ X` and the object
of `X(V)` given by `x : V ⟶ X`, where `R` is `V ×_X V`: the evaluation of the isomorphism
`TauCeti.Stack.quotient.πCompIsomDescIso` at the identity of `V`. -/
-- The groupoid is written as in the type of `πCompIsomDescIso`, not as `isomGroupoid x`: otherwise
-- checking the statements of `coverObjIso_hom` and `coverObjIso_inv` unfolds the quotient stack.
def coverObjIso {V : Scheme.{u}} (x : (ofScheme V).Hom X) :
    ((Stack.quotient.π Scheme.fppfTopology
          (GroupoidObject.isom (P := (Scheme.fppfTopology.yoneda.obj V).obj) x) ≫
        Stack.quotient.isomDesc (P := (Scheme.fppfTopology.yoneda.obj V).obj)
          Scheme.fppfTopology x).app (.mk (op V))).toFunctor.obj
            ((ofScheme.objEquiv V V).symm (𝟙 V)) ≅
      (x.app (.mk (op V))).toFunctor.obj ((ofScheme.objEquiv V V).symm (𝟙 V)) :=
  (StrongTrans.evaluation X.toSchPseudofunctor ((ofScheme.objEquiv V V).symm (𝟙 V))).mapIso
    (Stack.quotient.πCompIsomDescIso (P := (Scheme.fppfTopology.yoneda.obj V).obj)
      Scheme.fppfTopology x)

/-- The isomorphism `coverObjIso x` is the component of `TauCeti.Stack.quotient.πCompIsomDescIso` at
the identity of `V`. -/
lemma coverObjIso_hom {V : Scheme.{u}} (x : (ofScheme V).Hom X) :
    (coverObjIso x).hom = ((Stack.quotient.πCompIsomDescIso
      (P := (Scheme.fppfTopology.yoneda.obj V).obj) Scheme.fppfTopology x).hom.as.app
        (.mk (op V))).toNatTrans.app ((ofScheme.objEquiv V V).symm (𝟙 V)) :=
  (rfl)

/-- The inverse of `coverObjIso x` is the component of the inverse of
`TauCeti.Stack.quotient.πCompIsomDescIso` at the identity of `V`. -/
lemma coverObjIso_inv {V : Scheme.{u}} (x : (ofScheme V).Hom X) :
    (coverObjIso x).inv = ((Stack.quotient.πCompIsomDescIso
      (P := (Scheme.fppfTopology.yoneda.obj V).obj) Scheme.fppfTopology x).inv.as.app
        (.mk (op V))).toNatTrans.app ((ofScheme.objEquiv V V).symm (𝟙 V)) :=
  (rfl)

end TauCeti.AlgebraicGeometry.StackInGroupoids.Hom
