/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.IsomGroupoid
public import TauCeti.AlgebraicGeometry.Stack.QCoh.Presentation

import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Fpqc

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
* `TauCeti.AlgebraicGeometry.Stacks.QCoh.coverDescentEquivCompForgetIso x hV`: the module on `U`
  underlying the descent datum of `F` is the value of `F` at the object of `X(U)` given by `x`,
  naturally in `F`.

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
  -- The source of `x` is `ofPresheaf U.obj` by definition of `ofSheaf`.
  have : StrongTrans.IsLocallyEssSurj (F := ofPresheaf.{u + 1} U.obj) x Scheme.fppfTopology := hx
  have : (Stack.quotient Scheme.fppfTopology
      (GroupoidObject.isom.{u + 1} (P := U.obj) x)).IsStack Scheme.fppfTopology :=
    isStack_quotient_isomGroupoid x
  Stack.quotient.isomCoconeEquivalence (P := U.obj) Scheme.fppfTopology x qcohPseudofunctor.{u}

/-- The functor of `coverEquiv` sends a quasi-coherent module on `X` to the cocone of its
restriction along the morphism from the prestack of `U ×_X U ⇉ U`, and a morphism to its
restriction. -/
@[simp]
lemma coverEquiv_functor :
    (coverEquiv x).functor =
      precomp qcohPseudofunctor.{u} (Stack.quotient.isomDesc (P := U.obj) Scheme.fppfTopology x) ⋙
        precomp qcohPseudofunctor.{u}
            (Stack.quotient.unit Scheme.fppfTopology (isomGroupoid x)) ⋙
          GroupoidObject.Cocone.ofStrongTransFunctor (isomGroupoid x) qcohPseudofunctor.{u} :=
  -- The source of `x` is `ofPresheaf U.obj` by definition of `ofSheaf`.
  have : StrongTrans.IsLocallyEssSurj (F := ofPresheaf.{u + 1} U.obj) x Scheme.fppfTopology := hx
  have : (Stack.quotient Scheme.fppfTopology
      (GroupoidObject.isom.{u + 1} (P := U.obj) x)).IsStack Scheme.fppfTopology :=
    isStack_quotient_isomGroupoid x
  Stack.quotient.isomCoconeEquivalence_functor (P := U.obj) Scheme.fppfTopology x _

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
  -- The source of `x` is the stack of the presheaf represented by `U`, by definition of `ofScheme`.
  have : StrongTrans.IsLocallyEssSurj
      (F := ofPresheaf.{u + 1} (Scheme.fppfTopology.yoneda.obj U).obj) x Scheme.fppfTopology := hx
  have : (Stack.quotient Scheme.fppfTopology (GroupoidObject.isom.{u + 1}
      (P := (Scheme.fppfTopology.yoneda.obj U).obj) x)).IsStack Scheme.fppfTopology :=
    isStack_quotient_isomGroupoid (U := Scheme.fppfTopology.yoneda.obj U) x
  Stack.quotient.isomDescentDatumEquivalence (P := (Scheme.fppfTopology.yoneda.obj U).obj)
    Scheme.fppfTopology x (isomGroupoidRepresentableBy x) hV qcohPseudofunctor.{u}

/-- The functor of `coverDescentEquiv` sends a quasi-coherent module on `X` to the descent datum of
its cocone. -/
lemma coverDescentEquiv_functor :
    (coverDescentEquiv x hV).functor =
      (coverEquiv (U := Scheme.fppfTopology.yoneda.obj U) (hx := hx) x).functor ⋙
        GroupoidObject.Cocone.toDescentDatum (isomGroupoidRepresentableBy x) hV _ :=
  -- The source of `x` is the stack of the presheaf represented by `U`, by definition of `ofScheme`.
  have : StrongTrans.IsLocallyEssSurj
      (F := ofPresheaf.{u + 1} (Scheme.fppfTopology.yoneda.obj U).obj) x Scheme.fppfTopology := hx
  have : (Stack.quotient Scheme.fppfTopology (GroupoidObject.isom.{u + 1}
      (P := (Scheme.fppfTopology.yoneda.obj U).obj) x)).IsStack Scheme.fppfTopology :=
    isStack_quotient_isomGroupoid (U := Scheme.fppfTopology.yoneda.obj U) x
  Stack.quotient.isomDescentDatumEquivalence_functor
    (P := (Scheme.fppfTopology.yoneda.obj U).obj) Scheme.fppfTopology x
      (isomGroupoidRepresentableBy x) hV qcohPseudofunctor.{u}

/-- The quasi-coherent module on `U` underlying the descent datum of a quasi-coherent module `F` on
`X` is the value of `F` at the image of the identity of `U` under `U ⟶ [U/V] ⟶ X`. -/
lemma coverDescentEquiv_functor_comp_forget :
    (coverDescentEquiv x hV).functor ⋙
        GroupoidObject.DescentDatum.forget (isomGroupoidRepresentableBy x) hV _ =
      evaluation (((Stack.quotient.π Scheme.fppfTopology (isomGroupoid x) ≫
        Stack.quotient.isomDesc (P := (Scheme.fppfTopology.yoneda.obj U).obj)
          Scheme.fppfTopology x).app (.mk (op U))).toFunctor.obj
            ((ofScheme.objEquiv U U).symm (𝟙 U))) := by
  -- The source of `x` is the stack of the presheaf represented by `U`, by definition of `ofScheme`.
  have : StrongTrans.IsLocallyEssSurj
      (F := ofPresheaf.{u + 1} (Scheme.fppfTopology.yoneda.obj U).obj) x Scheme.fppfTopology := hx
  have : (Stack.quotient Scheme.fppfTopology (GroupoidObject.isom.{u + 1}
      (P := (Scheme.fppfTopology.yoneda.obj U).obj) x)).IsStack Scheme.fppfTopology :=
    isStack_quotient_isomGroupoid (U := Scheme.fppfTopology.yoneda.obj U) x
  refine (Stack.quotient.isomDescentDatumEquivalence_functor_comp_forget
    (P := (Scheme.fppfTopology.yoneda.obj U).obj) Scheme.fppfTopology x
      (isomGroupoidRepresentableBy x) hV qcohPseudofunctor.{u}).trans ?_
  -- The presheaf of objects of `isomGroupoid x` is by definition the presheaf represented by `U`,
  -- whose section `𝟙 U` appears on both sides.
  rw [ofScheme.objEquiv_eq_ofPresheaf_objEquiv, isomGroupoidRepresentableBy_homEquiv]
  rfl

/-- The quasi-coherent module on `U` underlying the descent datum of a quasi-coherent module `F` on
`X` is the value of `F` at the object of `X(U)` given by `x : U ⟶ X`, naturally in `F`. -/
def coverDescentEquivCompForgetIso :
    (coverDescentEquiv x hV).functor ⋙
        GroupoidObject.DescentDatum.forget (isomGroupoidRepresentableBy x) hV _ ≅
      evaluation ((x.app (.mk (op U))).toFunctor.obj ((ofScheme.objEquiv U U).symm (𝟙 U))) :=
  eqToIso (coverDescentEquiv_functor_comp_forget x hV) ≪≫ evaluationCongr (coverObjIso x)

/-- Up to the identification of objects, the component of `coverDescentEquivCompForgetIso` at `F` is
the value of `F` at the isomorphism `coverObjIso x`. -/
lemma coverDescentEquivCompForgetIso_hom_app (F : QCoh X) :
    (coverDescentEquivCompForgetIso x hV).hom.app F =
      eqToHom (Functor.congr_obj (coverDescentEquiv_functor_comp_forget x hV) F) ≫
        (F.value U).map (coverObjIso x).hom :=
  congrArg (· ≫ _) (eqToHom_app (coverDescentEquiv_functor_comp_forget x hV) F)

/-- Up to the identification of objects, the component of the inverse of
`coverDescentEquivCompForgetIso` at `F` is the value of `F` at the inverse of `coverObjIso x`. -/
lemma coverDescentEquivCompForgetIso_inv_app (F : QCoh X) :
    (coverDescentEquivCompForgetIso x hV).inv.app F =
      (F.value U).map (coverObjIso x).inv ≫
        eqToHom (Functor.congr_obj (coverDescentEquiv_functor_comp_forget x hV).symm F) :=
  congrArg (_ ≫ ·) (eqToHom_app (coverDescentEquiv_functor_comp_forget x hV).symm F)

end Scheme

end TauCeti.AlgebraicGeometry.Stacks.QCoh
