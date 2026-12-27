/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Representable.Diagonal
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Isom

import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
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
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isEquivalence_isomDesc_isomGroupoid_app`: if every
  object of `X` comes fppf locally from `U`, then the quotient of `U` by the groupoid of
  isomorphisms is equivalent to `X`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isomGroupoidRepresentableBy`: the presheaf of
  objects of the groupoid of isomorphisms of a morphism from a scheme is represented by the scheme.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.coverObjIso`: for a morphism `x : V ⟶ X` from a
  scheme, the object of `X(V)` given by `V ⟶ [V/R] ⟶ X`, where `R` is `V ×_X V`, is isomorphic to
  the object given by `x`.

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

/-- The quotient of an fppf sheaf `U` by the groupoid of isomorphisms of a morphism from `U` to a
stack in groupoids is a stack. -/
instance isStack_quotient_isomGroupoid (x : (ofSheaf U).Hom X) :
    (Stack.quotient Scheme.fppfTopology (isomGroupoid x)).IsStack Scheme.fppfTopology :=
  Stack.isStack_stackification _ _ fun _ _ hR ↦
    Precoverage.exists_ofArrows_le_of_mem_toGrothendieck _ hR

/-- If every object of `X` comes fppf locally from `x : U ⟶ X`, the canonical morphism from the
quotient of `U` by the groupoid `U ×_X U ⇉ U` to `X` is an equivalence on fibres. -/
theorem isEquivalence_isomDesc_isomGroupoid_app (x : (ofSheaf U).Hom X)
    [hx : StrongTrans.IsLocallyEssSurj (F := (ofSheaf U).toSchPseudofunctor)
      (G := X.toSchPseudofunctor) x Scheme.fppfTopology] (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((Stack.quotient.isomDesc (P := U.obj) Scheme.fppfTopology x).app T).toFunctor.IsEquivalence :=
  -- The source of `x` is `ofPresheaf U.obj` by definition of `ofSheaf`.
  have : StrongTrans.IsLocallyEssSurj (F := ofPresheaf.{u + 1} U.obj) x Scheme.fppfTopology := hx
  have : (Stack.quotient Scheme.fppfTopology
      (GroupoidObject.isom.{u + 1} (P := U.obj) x)).IsStack Scheme.fppfTopology :=
    isStack_quotient_isomGroupoid x
  Stack.quotient.isEquivalence_isomDesc_app (P := U.obj) Scheme.fppfTopology x T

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
of `X(V)` given by `x : V ⟶ X`, where `R` is `V ×_X V`: the component of the isomorphism
`TauCeti.Stack.quotient.πCompIsomDescIso` at the identity of `V`. -/
def coverObjIso {V : Scheme.{u}} (x : (ofScheme V).Hom X) :
    ((Stack.quotient.π Scheme.fppfTopology (isomGroupoid x) ≫
        Stack.quotient.isomDesc (P := (Scheme.fppfTopology.yoneda.obj V).obj)
          Scheme.fppfTopology x).app (.mk (op V))).toFunctor.obj
            ((ofScheme.objEquiv V V).symm (𝟙 V)) ≅
      (x.app (.mk (op V))).toFunctor.obj ((ofScheme.objEquiv V V).symm (𝟙 V)) :=
  (Cat.Hom.toNatIso (StrongTrans.isoApp
    (Stack.quotient.πCompIsomDescIso (P := (Scheme.fppfTopology.yoneda.obj V).obj)
      Scheme.fppfTopology x) (.mk (op V)))).app _

/-- The isomorphism `coverObjIso x` is the component of `TauCeti.Stack.quotient.πCompIsomDescIso` at
the identity of `V`. -/
lemma coverObjIso_hom {V : Scheme.{u}} (x : (ofScheme V).Hom X) :
    (coverObjIso x).hom = ((Stack.quotient.πCompIsomDescIso
      (P := (Scheme.fppfTopology.yoneda.obj V).obj) Scheme.fppfTopology x).hom.as.app
        (.mk (op V))).toNatTrans.app ((ofScheme.objEquiv V V).symm (𝟙 V)) :=
  congrArg (fun m => m.toNatTrans.app ((ofScheme.objEquiv V V).symm (𝟙 V)))
    (StrongTrans.isoApp_hom (Stack.quotient.πCompIsomDescIso
      (P := (Scheme.fppfTopology.yoneda.obj V).obj) Scheme.fppfTopology x) (.mk (op V)))

/-- The inverse of `coverObjIso x` is the component of the inverse of
`TauCeti.Stack.quotient.πCompIsomDescIso` at the identity of `V`. -/
lemma coverObjIso_inv {V : Scheme.{u}} (x : (ofScheme V).Hom X) :
    (coverObjIso x).inv = ((Stack.quotient.πCompIsomDescIso
      (P := (Scheme.fppfTopology.yoneda.obj V).obj) Scheme.fppfTopology x).inv.as.app
        (.mk (op V))).toNatTrans.app ((ofScheme.objEquiv V V).symm (𝟙 V)) :=
  congrArg (fun m => m.toNatTrans.app ((ofScheme.objEquiv V V).symm (𝟙 V)))
    (StrongTrans.isoApp_inv (Stack.quotient.πCompIsomDescIso
      (P := (Scheme.fppfTopology.yoneda.obj V).obj) Scheme.fppfTopology x) (.mk (op V)))

end TauCeti.AlgebraicGeometry.StackInGroupoids.Hom
