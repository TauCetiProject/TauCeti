/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Representable.Diagonal
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Isom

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
  `x`. Its presheaf of arrows is a sheaf (`StackInGroupoids.Hom.isSheaf_isomGroupoid_R`), and if
  `x` is a section of a morphism `X ⟶ U`, then its source and target agree
  (`StackInGroupoids.Hom.isomGroupoid_s_eq_t`).
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isAlgebraicSpace_isomGroupoid_R`: the presheaf of
  arrows is an algebraic space if `U` is one and the diagonal of `X` is representable by algebraic
  spaces.

## References

* [Stacks Project, Lemma 94.16.1](https://stacks.math.columbia.edu/tag/04T4)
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

/-- The presheaf of arrows of the groupoid of isomorphisms of a morphism from an fppf sheaf to a
stack in groupoids is an fppf sheaf. -/
theorem isSheaf_isomGroupoid_R (x : (ofSheaf U).Hom X) :
    Presieve.IsSheaf Scheme.fppfTopology (isomGroupoid x).R :=
  GroupoidObject.isom.isSheaf_R.{u + 1} (P := U.obj) x
    ((isSheaf_iff_isSheaf_of_type _ _).1 U.property)

/-- **The space of isomorphisms is an algebraic space**: if `U` is an algebraic space and the
diagonal of `X` is representable by algebraic spaces, for instance if `X` is an algebraic stack,
then the presheaf of arrows of the groupoid of isomorphisms of `x : U ⟶ X`, which is `U ×_X U`,
is an algebraic space. -/
theorem isAlgebraicSpace_isomGroupoid_R (h : IsRepresentableBySpaces (diagonal X))
    (hU : Spaces.IsAlgebraicSpace U.obj) (x : (ofSheaf U).Hom X) :
    Spaces.IsAlgebraicSpace (isomGroupoid x).R := by
  let ψ := GroupoidObject.isom.toStrongTrans.{u + 1} (P := U.obj) x
  have hU' : IsRepresentableBySpace (ofPresheaf.{u + 1} (isomGroupoid x).X) :=
    (isRepresentableBySpace_ofPresheaf_iff _).2 hU
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((GroupoidObject.toTwoFiberProduct ψ).app S).toFunctor.IsEquivalence :=
    have hψ := GroupoidObject.isom.fullyFaithfulToStrongTransApp.{u + 1} (P := U.obj) x S
    have := hψ.full
    have := hψ.faithful
    GroupoidObject.isEquivalence_toTwoFiberProduct_app ψ S
  exact (isRepresentableBySpace_ofPresheaf_iff _).1
    ((isRepresentableBySpace_iff_of_isEquivalence (GroupoidObject.toTwoFiberProduct ψ)).2
        ((h.of_diagonal_of_isRepresentableBySpace hU' _).isRepresentableBySpace_twoFiberProduct
          hU' _))

/-- **The groupoid of isomorphisms of a section is a sheaf of groups over `U`**: if `x` is a section
of a morphism `q : X ⟶ U`, then the source and the target of the groupoid of isomorphisms of `x`
agree. -/
theorem isomGroupoid_s_eq_t {q : X.Hom (ofSheaf U)} {x : (ofSheaf U).Hom X}
    (e : (x ≫ q : (ofSheaf U).toSchPseudofunctor ⟶ (ofSheaf U).toSchPseudofunctor) ≅ 𝟙 _) :
    (isomGroupoid x).s = (isomGroupoid x).t :=
  GroupoidObject.isom.s_eq_t.{u + 1} (P := U.obj) (x := x) (q := q) e

/-- The pseudofunctor of the groupoid of isomorphisms of a morphism to a stack in groupoids is a
prestack. -/
instance isPrestack_toPseudofunctor_isomGroupoid (x : (ofSheaf U).Hom X) :
    (GroupoidObject.toPseudofunctor.{u + 1} (isomGroupoid x)).IsPrestack Scheme.fppfTopology :=
  GroupoidObject.isom.isPrestack_toPseudofunctor.{u + 1} (P := U.obj) x

end TauCeti.AlgebraicGeometry.StackInGroupoids.Hom
