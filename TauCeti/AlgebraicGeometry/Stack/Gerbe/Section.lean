/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.AlgebraicGeometry.Stack.Gerbe.Over
public import TauCeti.AlgebraicGeometry.Stack.PointSet
public import TauCeti.AlgebraicGeometry.Stack.Representable.Diagonal
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Section

import TauCeti.AlgebraicGeometry.Stack.LocallyEssSurj
import TauCeti.AlgebraicGeometry.Stack.Representable.Comp

/-!
# Gerbes with a section are classifying stacks

Let `q : X ⟶ U` be a gerbe over an fppf sheaf `U`, for instance over an algebraic space, where `X`
is a stack in groupoids over schemes, and let `x : U ⟶ X` be a section of `q`. The groupoid
`(U, G)` of isomorphisms of `x`, whose arrows over a scheme `T` are the isomorphisms `x a ≅ x b` for
`a, b ∈ U(T)`, has equal source and target, because such an isomorphism exists only if `a = b`. So
it is a sheaf of groups `G = Isom(x, x)` over `U`, acting trivially on `U`, and the canonical
morphism `[U/G] ⟶ X`, which sends the trivial torsor to `x`, is an equivalence (Stacks, Morphisms
of Stacks, Lemma 101.28.6 (06QB)). If `U` is an algebraic space and the diagonal of `X` is
representable by algebraic spaces, for instance if `X` is an algebraic stack, then `G` is an
algebraic space. The section `x` is surjective on points.

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isomGroupoid x`: the groupoid of isomorphisms of a
  morphism `x : U ⟶ X` from an fppf sheaf to a stack in groupoids. Its presheaf of arrows is a sheaf
  (`StackInGroupoids.Hom.isSheaf_isomGroupoid_R`), and if `x` is a section of a morphism `X ⟶ U`,
  then its source and target agree (`StackInGroupoids.Hom.isomGroupoid_s_eq_t`).
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isAlgebraicSpace_isomGroupoid_R`: the presheaf of
  arrows is an algebraic space if `U` is one and the diagonal of `X` is representable by algebraic
  spaces.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsGerbeOver.classifyingEquiv`: the equivalence
  `[U/G] ≃ X`, with `StackInGroupoids.Hom.IsGerbeOver.πCompClassifyingEquivIso`: it sends the
  projection `U ⟶ [U/G]`, the trivial torsor, to `x`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsGerbeOver.pointSetMap_surjective_of_section`:
  the section `x` is surjective on points.

## References

* [Stacks Project, Lemma 101.28.6](https://stacks.math.columbia.edu/tag/06QB)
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
        ((isRepresentableBySpaces_of_diagonal h hU' _).isRepresentableBySpace_twoFiberProduct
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

/-- The quotient of an fppf sheaf by the groupoid of isomorphisms of a morphism to a stack in
groupoids is a stack. -/
instance isStack_quotient_isomGroupoid (x : (ofSheaf U).Hom X) :
    (Stack.quotient Scheme.fppfTopology (isomGroupoid x)).IsStack Scheme.fppfTopology :=
  Stack.isStack_stackification _ _ fun _ _ hR ↦
    Precoverage.exists_ofArrows_le_of_mem_toGrothendieck _ hR

namespace IsGerbeOver

variable {q : X.Hom (ofSheaf U)} (hq : q.IsGerbeOver) {x : (ofSheaf U).Hom X}
  (e : (x ≫ q : (ofSheaf U).toSchPseudofunctor ⟶ (ofSheaf U).toSchPseudofunctor) ≅ 𝟙 _)

include hq e in
/-- A section of a gerbe is surjective on points: every object of the gerbe is fppf-locally
isomorphic to a value of the section. -/
theorem pointSetMap_surjective_of_section :
    Function.Surjective (SchPseudofunctor.pointSetMap x) :=
  have : StrongTrans.IsRelativeGerbe (F := X.toSchPseudofunctor)
    (G := ofPresheaf.{u + 1} U.obj) q Scheme.fppfTopology := hq
  have : StrongTrans.IsLocallyEssSurj (F := (ofSheaf U).toSchPseudofunctor)
    (G := X.toSchPseudofunctor) x Scheme.fppfTopology :=
    StrongTrans.isLocallyEssSurj_of_section (F := X.toSchPseudofunctor)
      (G := ofPresheaf.{u + 1} U.obj) (q := q) e
  SchPseudofunctor.pointSetMap_surjective_of_isLocallyEssSurj x

include hq e in
/-- **A gerbe with a section is a classifying stack** (Stacks, Lemma 101.28.6 (06QB)): if `x` is a
section of a gerbe `q : X ⟶ U` over an fppf sheaf, for instance over an algebraic space, and
`G = Isom(x, x)` is the sheaf of groups over `U` of automorphisms of `x`, then `X` is equivalent to
the quotient stack `[U/G]` of the trivial action. -/
def classifyingEquiv :
    Bicategory.Equivalence (Stack.quotient Scheme.fppfTopology (isomGroupoid x))
      X.toSchPseudofunctor :=
  have : StrongTrans.IsRelativeGerbe (F := X.toSchPseudofunctor)
    (G := ofPresheaf.{u + 1} U.obj) q Scheme.fppfTopology := hq
  Stack.quotient.gerbeEquivalence (P := U.obj) Scheme.fppfTopology q x e

/-- The equivalence `[U/G] ≃ X` is the canonical morphism, which is the identity on arrows. -/
@[simp]
lemma classifyingEquiv_hom : (classifyingEquiv hq e).hom =
    Stack.quotient.isomDesc (P := U.obj) Scheme.fppfTopology x :=
  have : StrongTrans.IsRelativeGerbe (F := X.toSchPseudofunctor)
    (G := ofPresheaf.{u + 1} U.obj) q Scheme.fppfTopology := hq
  Stack.quotient.gerbeEquivalence_hom (P := U.obj) Scheme.fppfTopology q x e

/-- **The trivial torsor corresponds to `x`**: the equivalence `[U/G] ≃ X` sends the projection
`U ⟶ [U/G]` to the given section. -/
def πCompClassifyingEquivIso :
    Stack.quotient.π Scheme.fppfTopology (isomGroupoid x) ≫ (classifyingEquiv hq e).hom ≅ x :=
  have : StrongTrans.IsRelativeGerbe (F := X.toSchPseudofunctor)
    (G := ofPresheaf.{u + 1} U.obj) q Scheme.fppfTopology := hq
  Stack.quotient.πCompGerbeEquivalenceIso (P := U.obj) Scheme.fppfTopology q x e

end IsGerbeOver

end TauCeti.AlgebraicGeometry.StackInGroupoids.Hom
