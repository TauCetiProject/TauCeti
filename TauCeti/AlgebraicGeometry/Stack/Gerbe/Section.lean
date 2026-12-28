/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Sheafify
public import TauCeti.AlgebraicGeometry.Stack.Gerbe.Over
public import TauCeti.AlgebraicGeometry.Stack.IsomGroupoid
public import TauCeti.AlgebraicGeometry.Stack.PointSet
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Section

import TauCeti.AlgebraicGeometry.Stack.LocallyEssSurj

/-!
# Gerbes with a section are classifying stacks

Let `q : X ⟶ U` be a gerbe over an fppf sheaf `U`, for instance over an algebraic space, where `X`
is a stack in groupoids over schemes, and let `x : U ⟶ X` be a section of `q`. The groupoid
`(U, G)` of isomorphisms of `x`, whose arrows over a scheme `T` are the isomorphisms `x a ≅ x b` for
`a, b ∈ U(T)` (`StackInGroupoids.Hom.isomGroupoid x`), has equal source and target, because such an
isomorphism exists only if `a = b`. So it is a sheaf of groups `G = Isom(x, x)` over `U`, acting
trivially on `U`, and the canonical morphism `[U/G] ⟶ X`, which sends the trivial torsor to `x`, is
an equivalence (Stacks, Morphisms of Stacks, Lemma 101.28.6 (06QG)). Here `[U/G]` is the quotient by
the groupoid `(U, G)`; the quotient `CategoryTheory.Over.actionQuotient` does not apply, because it
is defined for a group scheme acting on a scheme, and `U` and `G` are sheaves. If `U` is an
algebraic space and the diagonal of `X` is representable by algebraic spaces, for instance if `X` is
an algebraic stack, then `G` is an algebraic space
(`StackInGroupoids.Hom.isAlgebraicSpace_isomGroupoid_R_of_diagonal`). The section `x` is surjective
on points.

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsGerbeOver.classifyingEquiv`: the equivalence
  `[U/G] ≃ X`, with `StackInGroupoids.Hom.IsGerbeOver.πCompClassifyingEquivIso`: it sends the
  projection `U ⟶ [U/G]`, the trivial torsor, to `x`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsGerbeOver.πCompClassifyingEquivCompIso`: the
  composite `U ⟶ [U/G] ≃ X ⟶ U` is the identity.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsGerbeOver.pointSetMap_surjective_of_section`:
  the section `x` is surjective on points.

## References

* [Stacks Project, Lemma 101.28.6](https://stacks.math.columbia.edu/tag/06QG)
-/

public noncomputable section

open CategoryTheory Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.Hom

open _root_.AlgebraicGeometry TauCeti.CategoryTheory

universe u

variable {X : StackInGroupoids.{u}} {U : Sheaf Scheme.fppfTopology.{u} (Type u)}

namespace IsGerbeOver

/-- A gerbe over an fppf sheaf `U` is a relative gerbe over the discrete pseudofunctor of the
presheaf `U.obj`. The pseudofunctor of `ofSheaf U` is this one by definition, but instance search
does not unfold `ofSheaf`, so the results on a site need the instance in this form. -/
private lemma isRelativeGerbe_ofPresheaf {q : X.Hom (ofSheaf U)} (hq : q.IsGerbeOver) :
    StrongTrans.IsRelativeGerbe (F := X.toSchPseudofunctor) (G := ofPresheaf.{u + 1} U.obj) q
      Scheme.fppfTopology :=
  hq

variable {q : X.Hom (ofSheaf U)} (hq : q.IsGerbeOver) {x : (ofSheaf U).Hom X}
  (e : (x ≫ q : (ofSheaf U).toSchPseudofunctor ⟶ (ofSheaf U).toSchPseudofunctor) ≅ 𝟙 _)

include hq e in
/-- A section of a gerbe is surjective on points: every object of the gerbe is fppf-locally
isomorphic to a value of the section. -/
theorem pointSetMap_surjective_of_section :
    Function.Surjective (SchPseudofunctor.pointSetMap x) :=
  have := hq.isRelativeGerbe_ofPresheaf
  -- The source of `x` is `ofPresheaf U.obj` by definition of `ofSheaf`.
  have : StrongTrans.IsLocallyEssSurj (F := (ofSheaf U).toSchPseudofunctor)
    (G := X.toSchPseudofunctor) x Scheme.fppfTopology :=
    StrongTrans.isLocallyEssSurj_of_section (F := X.toSchPseudofunctor)
      (G := ofPresheaf.{u + 1} U.obj) (q := q) e
  SchPseudofunctor.pointSetMap_surjective_of_isLocallyEssSurj
    Scheme.fppfTopology_le_fpqcTopology x

include hq e in
/-- **A gerbe with a section is a classifying stack** (Stacks, Lemma 101.28.6 (06QG)): if `x` is a
section of a gerbe `q : X ⟶ U` over an fppf sheaf, for instance over an algebraic space, and
`G = Isom(x, x)` is the sheaf of groups over `U` of automorphisms of `x`, then `X` is equivalent to
the quotient stack `[U/G]` of the trivial action. -/
def classifyingEquiv :
    Bicategory.Equivalence (Stack.quotient Scheme.fppfTopology (isomGroupoid x))
      X.toSchPseudofunctor :=
  have := hq.isRelativeGerbe_ofPresheaf
  Stack.quotient.gerbeEquivalence (P := U.obj) Scheme.fppfTopology q x e

/-- The equivalence `[U/G] ≃ X` is the canonical morphism `Stack.quotient.isomDesc` of the groupoid
of isomorphisms of `x`. -/
@[simp]
lemma classifyingEquiv_hom : (classifyingEquiv hq e).hom =
    Stack.quotient.isomDesc (P := U.obj) Scheme.fppfTopology x :=
  have := hq.isRelativeGerbe_ofPresheaf
  Stack.quotient.gerbeEquivalence_hom (P := U.obj) Scheme.fppfTopology q x e

/-- **The trivial torsor corresponds to `x`**: the equivalence `[U/G] ≃ X` sends the projection
`U ⟶ [U/G]` to the given section. -/
def πCompClassifyingEquivIso :
    Stack.quotient.π Scheme.fppfTopology (isomGroupoid x) ≫ (classifyingEquiv hq e).hom ≅ x :=
  have := hq.isRelativeGerbe_ofPresheaf
  Stack.quotient.πCompGerbeEquivalenceIso (P := U.obj) Scheme.fppfTopology q x e

/-- The composite `U ⟶ [U/G] ≃ X ⟶ U` of the projection, the equivalence and the gerbe is the
identity. -/
def πCompClassifyingEquivCompIso :
    (Stack.quotient.π Scheme.fppfTopology (isomGroupoid x) ≫ (classifyingEquiv hq e).hom ≫ q :
      (ofSheaf U).toSchPseudofunctor ⟶ (ofSheaf U).toSchPseudofunctor) ≅ 𝟙 _ :=
  have := hq.isRelativeGerbe_ofPresheaf
  Stack.quotient.πCompGerbeEquivalenceCompIso (P := U.obj) Scheme.fppfTopology q x e

end IsGerbeOver

end TauCeti.AlgebraicGeometry.StackInGroupoids.Hom
