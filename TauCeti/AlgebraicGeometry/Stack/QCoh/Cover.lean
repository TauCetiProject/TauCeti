/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.IsomGroupoid
public import TauCeti.AlgebraicGeometry.Stack.QCoh.Presentation

/-!
# Descent of quasi-coherent modules along a covering of a stack

Let `X` be a stack in groupoids over schemes and `x : U ⟶ X` a morphism from an fppf sheaf through
which every object of `X` factors fppf locally. This holds if `x` is representable by algebraic
spaces, flat, locally of finite presentation and surjective on points
(`TauCeti.AlgebraicGeometry.SchPseudofunctor.isLocallyEssSurj_of_flat_of_surjective`). Then `X` is
the quotient of `U` by the groupoid `U ×_X U ⇉ U` of isomorphisms of `x`, so a quasi-coherent module
on `X` is a quasi-coherent module `M` on `U` with descent data: isomorphisms `a^* M ≅ b^* M` for all
`a b : T ⟶ U` with an isomorphism `x a ≅ x b` in `X(T)`, compatible with restriction and with
composition. If `U` is a scheme and `U ×_X U` is represented by a scheme `V`, this is one
isomorphism `s^* M ≅ t^* M` on `V` which satisfies the cocycle condition.

## Main declarations

* `TauCeti.AlgebraicGeometry.Stacks.QCoh.coverEquiv x`: quasi-coherent modules on `X` are cocones
  under the groupoid of isomorphisms of `x`.
* `TauCeti.AlgebraicGeometry.Stacks.QCoh.coverDescentEquiv x hV`: if `V` represents `U ×_X U`, they
  are quasi-coherent modules on `U` with descent data.
* `TauCeti.AlgebraicGeometry.Stacks.QCoh.coverDescentEquivObjIso`: the module on `U` underlying the
  descent datum of `F` is the value of `F` at the object of `X(U)` given by `x`.

## References

* [Stacks Project, Proposition 96.14.3](https://stacks.math.columbia.edu/tag/06WT)
* [Stacks Project, Lemma 94.16.2](https://stacks.math.columbia.edu/tag/04T5)
-/

public noncomputable section

open CategoryTheory Bicategory Opposite Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory (GroupoidObject)

universe u

namespace TauCeti.AlgebraicGeometry.Stacks.QCoh

open _root_.AlgebraicGeometry StackInGroupoids StackInGroupoids.Hom
open TauCeti.AlgebraicGeometry.Descent (qcohPseudofunctor)

variable {X : StackInGroupoids.{u}}

section Sheaf

variable {U : Sheaf Scheme.fppfTopology.{u} (Type u)} (x : (ofSheaf U).Hom X)
  [hx : StrongTrans.IsLocallyEssSurj (F := (ofSheaf U).toSchPseudofunctor)
    (G := X.toSchPseudofunctor) x Scheme.fppfTopology]

/-- **Descent of quasi-coherent modules along a covering of a stack**: if every object of `X` comes
fppf locally from `x : U ⟶ X`, quasi-coherent modules on `X` are cocones under the groupoid
`U ×_X U ⇉ U` with values in quasi-coherent modules, that is, quasi-coherent modules on `U` with an
isomorphism between the two pullbacks to `U ×_X U` compatible with composition. -/
def coverEquiv : QCoh X ≌ GroupoidObject.Cocone.{u + 1} (isomGroupoid x) qcohPseudofunctor.{u} :=
  have := isEquivalence_isomDesc_isomGroupoid_app x
  quotientEquiv (Stack.quotient.isomDesc (P := U.obj) Scheme.fppfTopology x)

/-- The cocone of a quasi-coherent module `F` on `X` is that of the restriction of `F` along the
morphism from the prestack of `U ×_X U ⇉ U`. -/
@[simp]
lemma coverEquiv_functor_obj (F : QCoh X) :
    (coverEquiv x).functor.obj F = GroupoidObject.Cocone.ofStrongTrans
      (Stack.quotient.unit Scheme.fppfTopology (isomGroupoid x) ≫
        Stack.quotient.isomDesc (P := U.obj) Scheme.fppfTopology x ≫ F) :=
  have := isEquivalence_isomDesc_isomGroupoid_app x
  quotientEquiv_functor_obj _ F

end Sheaf

section Scheme

variable {U V : Scheme.{u}} (x : (ofScheme U).Hom X)

-- The stack `ofScheme U` is by definition `ofSheaf (Scheme.fppfTopology.yoneda.obj U)`. Instance
-- search does not unfold it, so the instances for sheaves are supplied by name in this section.

variable (hV : (isomGroupoid x).R.RepresentableBy V)
  [hx : StrongTrans.IsLocallyEssSurj (F := (ofScheme U).toSchPseudofunctor)
    (G := X.toSchPseudofunctor) x Scheme.fppfTopology]

/-- **Quasi-coherent modules on a stack as modules on a covering**: if every object of `X` comes
fppf locally from a morphism `x : U ⟶ X` from a scheme and a scheme `V` represents `U ×_X U`, then
quasi-coherent modules on `X` are quasi-coherent modules `M` on `U` with an isomorphism
`s^* M ≅ t^* M` on `V` which satisfies the cocycle condition. -/
def coverDescentEquiv :
    QCoh X ≌ QuasicoherentDescentDatum (isomGroupoidRepresentableBy x) hV :=
  have := isEquivalence_isomDesc_isomGroupoid_app
    (U := Scheme.fppfTopology.yoneda.obj U) (hx := hx) x
  have := isPrestack_toPseudofunctor_isomGroupoid (U := Scheme.fppfTopology.yoneda.obj U) x
  presentationEquiv (Stack.quotient.isomDesc (P := (Scheme.fppfTopology.yoneda.obj U).obj)
    Scheme.fppfTopology x) _ hV

/-- The quasi-coherent module on `U` underlying the descent datum of a quasi-coherent module `F` on
`X` is the value of `F` at the object of `X(U)` given by `x : U ⟶ X`. -/
def coverDescentEquivObjIso (F : QCoh X) :
    ((coverDescentEquiv x hV).functor.obj F).obj ≅
      (F.value U).obj ((x.app (.mk (op U))).toFunctor.obj ((ofScheme.objEquiv U U).symm (𝟙 U))) :=
  have := isEquivalence_isomDesc_isomGroupoid_app
    (U := Scheme.fppfTopology.yoneda.obj U) (hx := hx) x
  have := isPrestack_toPseudofunctor_isomGroupoid (U := Scheme.fppfTopology.yoneda.obj U) x
  eqToIso (presentationEquiv_functor_obj_obj
      (Stack.quotient.isomDesc (P := (Scheme.fppfTopology.yoneda.obj U).obj)
        Scheme.fppfTopology x) _ hV F) ≪≫
    (F.value U).mapIso ((Cat.Hom.toNatIso (StrongTrans.isoApp
      (Stack.quotient.πCompIsomDescIso (P := (Scheme.fppfTopology.yoneda.obj U).obj)
        Scheme.fppfTopology x) (.mk (op U)))).app _) ≪≫
    eqToIso (by
      -- The presheaf of objects of `isomGroupoid x` is by definition the presheaf represented by
      -- `U`, whose section `𝟙 U` appears on both sides.
      rw [ofScheme.objEquiv_eq_ofPresheaf_objEquiv, homEquiv_isomGroupoidRepresentableBy]
      rfl)

end Scheme

end TauCeti.AlgebraicGeometry.Stacks.QCoh
