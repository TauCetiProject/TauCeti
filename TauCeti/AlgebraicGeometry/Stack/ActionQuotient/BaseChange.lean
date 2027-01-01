/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.ActionQuotient
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Precomp
public import TauCeti.CategoryTheory.Sites.GroupoidObject.AddAction.BaseChange

/-!
# Base change of the fppf quotient stack of an additive action

Let `E` be an additive group scheme over a scheme `X` acting on a scheme `C` over `X`, for instance
a vector bundle acting on a cone, and let `g : Y ⟶ X` be a morphism of schemes. The restriction of
the quotient stack `[C/E]` to schemes over `Y`, along `Over.map g`, is the quotient stack of the
pulled-back action: if `E'` acts on `C'` over `Y`, and `E' ⟶ E`, `C' ⟶ C` are cartesian over `g`,
additive and equivariant, then
`CategoryTheory.Over.addActionQuotient.baseChange : [C'/E'] ⟶ (Over.map g)^* [C/E]`
is an equivalence on every fibre (`CategoryTheory.Over.addActionQuotient.baseChangeEquivalence`),
and it sends the image of a point `t` of `C'` to the image of the corresponding point of `C`
(`CategoryTheory.Over.addActionQuotient.baseChangePointIso`).

The cartesian squares identify the points of `C'` and `E' ×_Y C'` over a scheme `T` over `Y` with
the points of `C` and `E ×_X C` over `T`, so the action groupoid of `E'` on `C'` is isomorphic to
the restriction of the action groupoid of `E` on `C` along `Over.map g`
(`TauCeti.CategoryTheory.AddModObj.actionGroupoid.precompHom`, for any functor). The quotient
stack of this restriction is the restriction of `[C/E]`, by
`TauCeti.Stack.quotient.precompEquivalence`, since `Over.map g` is cocontinuous for the fppf
topologies and the restriction of a stack along it is a stack.

## Main declarations

* `CategoryTheory.Over.addActionQuotient.baseChange`: the morphism `[C'/E'] ⟶ (Over.map g)^* [C/E]`.
* `CategoryTheory.Over.addActionQuotient.isEquivalence_baseChange_app`,
  `CategoryTheory.Over.addActionQuotient.baseChangeEquivalence`: it is an equivalence.
* `CategoryTheory.Over.addActionQuotient.unitCompBaseChangeIso`,
  `CategoryTheory.Over.addActionQuotient.baseChangePointIso`: its compatibility with the
  projections from the action groupoids and from `C'` and `C`.

## References

* K. Behrend and B. Fantechi, *The intrinsic normal cone*, Invent. Math. 128 (1997), §1.
* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
-/

public noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite
  Bicategory Pseudofunctor
open _root_.AlgebraicGeometry (Scheme)
open TauCeti.CategoryTheory TauCeti.CategoryTheory.AddModObj
open scoped Pseudofunctor.StrongTrans MonObj AddMonObj

namespace CategoryTheory.Over.addActionQuotient

variable {X Y : Scheme.{u}} {g : Y ⟶ X} {E C : Over X} [AddGrpObj E] [AddModObj E C]
  {E' C' : Over Y} [AddGrpObj E'] [AddModObj E' C']
  {ψE : (Over.map g).obj E' ⟶ E} {ψC : (Over.map g).obj C' ⟶ C}

variable (hE : IsPullback ψE.left E'.hom E.hom g) (hC : IsPullback ψC.left C'.hom C.hom g)
  (hadd : ∀ ⦃T : Over Y⦄ (e e' : T ⟶ E'),
    (Over.map g).map (e + e') ≫ ψE = (Over.map g).map e ≫ ψE + (Over.map g).map e' ≫ ψE)
  (hvadd : ∀ ⦃T : Over Y⦄ (e : T ⟶ E') (x : T ⟶ C'),
    (Over.map g).map (e +ᵥ x) ≫ ψC = ((Over.map g).map e ≫ ψE) +ᵥ ((Over.map g).map x ≫ ψC))

include hadd hvadd in
/-- **The base change of a quotient stack.** The morphism from `[C'/E']` to the restriction of
`[C/E]` along `Over.map g` induced by maps `ψE : E' ⟶ E` and `ψC : C' ⟶ C` over `g` compatible
with the group laws and the actions: the morphism of quotient stacks induced by
`TauCeti.CategoryTheory.AddModObj.actionGroupoid.precompHom`, followed by the comparison
`TauCeti.Stack.quotient.precompMap` of the quotient stack of the restricted action groupoid with the
restricted quotient stack. -/
def baseChange :
    addActionQuotient E' C' ⟶ (Over.map g).op.toPseudofunctor.comp (addActionQuotient E C) :=
  TauCeti.Stack.quotient.map (Scheme.fppfTopology.over Y)
      (actionGroupoid.precompHom hadd hvadd) ≫
    TauCeti.Stack.quotient.precompMap (Scheme.fppfTopology.over X) (Scheme.fppfTopology.over Y)
      (actionGroupoid E C) (Over.map g)

/-- The morphism `baseChange` is the morphism of quotient stacks induced by `precompHom`,
followed by `TauCeti.Stack.quotient.precompMap`. -/
lemma baseChange_def : baseChange hadd hvadd =
    TauCeti.Stack.quotient.map (Scheme.fppfTopology.over Y)
        (actionGroupoid.precompHom hadd hvadd) ≫
      TauCeti.Stack.quotient.precompMap (Scheme.fppfTopology.over X) (Scheme.fppfTopology.over Y)
        (actionGroupoid E C) (Over.map g) :=
  (rfl)

include hE hC in
/-- **The quotient stack of a pulled-back action is the pulled-back quotient stack.** If
`E' = Y ×_X E` and `C' = Y ×_X C` with the pulled-back group law and action, then the morphism
`[C'/E'] ⟶ (Over.map g)^* [C/E]` is an equivalence on every fibre. -/
theorem isEquivalence_baseChange_app (T : Over Y) :
    ((baseChange hadd hvadd).app (.mk (op T))).toFunctor.IsEquivalence :=
  have := actionGroupoid.isIso_precompHom_homR hE hC hadd hvadd
  have := TauCeti.Stack.quotient.isEquivalence_map_app (Scheme.fppfTopology.over Y)
    (actionGroupoid.precompHom hadd hvadd) GroupoidObject.Hom.isLocalEquivalence_of_isIso T
  have := TauCeti.Stack.quotient.isEquivalence_precompMap_app (Scheme.fppfTopology.over X)
    (Scheme.fppfTopology.over Y) (actionGroupoid E C) (Over.map g) T
  StrongTrans.isEquivalence_comp_app _ _ _

/-- The equivalence between the quotient stack `[C'/E']` of the pulled-back action and the
restriction of `[C/E]` along `Over.map g`. -/
def baseChangeEquivalence :
    Bicategory.Equivalence (addActionQuotient E' C')
      ((Over.map g).op.toPseudofunctor.comp (addActionQuotient E C)) :=
  have (a : LocallyDiscrete (Over Y)ᵒᵖ) : ((baseChange hadd hvadd).app a).toFunctor.IsEquivalence :=
    isEquivalence_baseChange_app hE hC hadd hvadd a.as.unop
  (baseChange hadd hvadd).equivalenceOfIsEquivalence

/-- The equivalence `baseChangeEquivalence` is `baseChange`. -/
@[simp]
lemma baseChangeEquivalence_hom :
    (baseChangeEquivalence hE hC hadd hvadd).hom = baseChange hadd hvadd :=
  (rfl)

/-- **The base change of quotient stacks is compatible with the projections.** The composite of the
projection to `[C'/E']` with `baseChange` is the composite of the morphism of groupoid-valued
pseudofunctors induced by `TauCeti.CategoryTheory.AddModObj.actionGroupoid.precompHom`, the
identification `TauCeti.CategoryTheory.GroupoidObject.toPseudofunctorPrecomp`, and the restriction
along `Over.map g` of the projection to `[C/E]`. It is assembled from
`TauCeti.Stack.quotient.unitCompMapIso` and `TauCeti.Stack.quotient.unitCompPrecompMapIso`. -/
def unitCompBaseChangeIso :
    TauCeti.Stack.quotient.unit (Scheme.fppfTopology.over Y) (actionGroupoid E' C') ≫
        baseChange hadd hvadd ≅
      ((actionGroupoid.precompHom hadd hvadd).toPseudofunctorMap ≫
          GroupoidObject.toPseudofunctorPrecomp (actionGroupoid E C) (Over.map g)) ≫
        (Over.map g).op.toPseudofunctor.whiskerLeft
          (TauCeti.Stack.quotient.unit (Scheme.fppfTopology.over X) (actionGroupoid E C)) :=
  whiskerLeftIso _ (eqToIso (baseChange_def hadd hvadd)) ≪≫ (Bicategory.associator _ _ _).symm ≪≫
    whiskerRightIso (TauCeti.Stack.quotient.unitCompMapIso _ _) _ ≪≫ Bicategory.associator _ _ _ ≪≫
    whiskerLeftIso _ (TauCeti.Stack.quotient.unitCompPrecompMapIso _ _ _ _) ≪≫
    (Bicategory.associator _ _ _).symm

/-- The isomorphism `unitCompBaseChangeIso` is `TauCeti.Stack.quotient.unitCompMapIso` whiskered by
`TauCeti.Stack.quotient.precompMap`, followed by `TauCeti.Stack.quotient.unitCompPrecompMapIso`
whiskered by the morphism induced by `precompHom`, up to `baseChange_def` and associators. -/
lemma unitCompBaseChangeIso_def : unitCompBaseChangeIso hadd hvadd =
    whiskerLeftIso _ (eqToIso (baseChange_def hadd hvadd)) ≪≫ (Bicategory.associator
        (TauCeti.Stack.quotient.unit (Scheme.fppfTopology.over Y) (actionGroupoid E' C'))
        (TauCeti.Stack.quotient.map (Scheme.fppfTopology.over Y)
          (actionGroupoid.precompHom hadd hvadd))
        (TauCeti.Stack.quotient.precompMap (Scheme.fppfTopology.over X)
          (Scheme.fppfTopology.over Y) (actionGroupoid E C) (Over.map g))).symm ≪≫
      whiskerRightIso (TauCeti.Stack.quotient.unitCompMapIso (Scheme.fppfTopology.over Y)
          (actionGroupoid.precompHom hadd hvadd))
        (TauCeti.Stack.quotient.precompMap (Scheme.fppfTopology.over X)
          (Scheme.fppfTopology.over Y) (actionGroupoid E C) (Over.map g)) ≪≫
      Bicategory.associator _ _ _ ≪≫
      whiskerLeftIso (actionGroupoid.precompHom hadd hvadd).toPseudofunctorMap
        (TauCeti.Stack.quotient.unitCompPrecompMapIso (Scheme.fppfTopology.over X)
          (Scheme.fppfTopology.over Y) (actionGroupoid E C) (Over.map g)) ≪≫
      (Bicategory.associator _ _ _).symm :=
  (rfl)

/-- The functor between groupoids of sections in the target of `unitCompBaseChangeIso` sends a
point `t` of `C'` to the point `ψC t` of `C`. -/
lemma toPseudofunctorMap_comp_toPseudofunctorPrecomp_app_obj {T : Over Y} (t : T ⟶ C') :
    (((actionGroupoid.precompHom hadd hvadd).toPseudofunctorMap ≫
        GroupoidObject.toPseudofunctorPrecomp (actionGroupoid E C) (Over.map g)).app
          (.mk (op T))).toFunctor.obj ⟨t⟩ = ⟨(Over.map g).map t ≫ ψC⟩ :=
  GroupoidObject.Fiber.ext <| by
    simp only [StrongTrans.comp_app, Cat.Hom.comp_toFunctor,
      GroupoidObject.toPseudofunctorPrecomp_app_toFunctor]
    exact (GroupoidObject.Hom.toPseudofunctorMap_app_toFunctor_obj_as _ _).trans
      (actionGroupoid.precompHom_homX_app hadd hvadd t)

/-- The morphism `baseChange` sends the image in `[C'/E']` of a point `t` of `C'` to the image in
`[C/E]` of the point `ψC t` of `C`: the component at `t` of `unitCompBaseChangeIso`. -/
def baseChangePointIso {T : Over Y} (t : T ⟶ C') :
    ((baseChange hadd hvadd).app (.mk (op T))).toFunctor.obj (point t) ≅
      point ((Over.map g).map t ≫ ψC) :=
  (Cat.Hom.toNatIso (StrongTrans.isoApp (unitCompBaseChangeIso hadd hvadd) (.mk (op T)))).app
      ⟨t⟩ ≪≫
    eqToIso (congrArg ((TauCeti.Stack.quotient.unit (Scheme.fppfTopology.over X)
      (actionGroupoid E C)).app (.mk (op ((Over.map g).obj T)))).toFunctor.obj
        (toPseudofunctorMap_comp_toPseudofunctorPrecomp_app_obj hadd hvadd t))

/-- The isomorphism `baseChangePointIso` is the component at `t` of `unitCompBaseChangeIso`. -/
lemma baseChangePointIso_def {T : Over Y} (t : T ⟶ C') :
    baseChangePointIso hadd hvadd t =
      (Cat.Hom.toNatIso (StrongTrans.isoApp (unitCompBaseChangeIso hadd hvadd)
          (.mk (op T)))).app ⟨t⟩ ≪≫
        eqToIso (congrArg ((TauCeti.Stack.quotient.unit (Scheme.fppfTopology.over X)
          (actionGroupoid E C)).app (.mk (op ((Over.map g).obj T)))).toFunctor.obj
            (toPseudofunctorMap_comp_toPseudofunctorPrecomp_app_obj hadd hvadd t)) :=
  (rfl)

end CategoryTheory.Over.addActionQuotient
