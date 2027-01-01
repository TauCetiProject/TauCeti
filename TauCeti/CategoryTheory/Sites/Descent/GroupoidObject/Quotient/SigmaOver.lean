/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.SigmaOver
public import TauCeti.CategoryTheory.Sites.Descent.SigmaOver
public import TauCeti.CategoryTheory.Sites.Descent.SigmaOver.Map

/-!
# Quotient stacks and the extension from a slice

Let `G` be a groupoid object in presheaves of sets on `Over S`, where `S` represents a sheaf for a
topology `J` on `C`. There are two ways to define the quotient stack of `G` as a stack on `C`: the
quotient stack of the extension `G.sigmaOver` of `G` to `C`, and the extension
`CategoryTheory.Pseudofunctor.sigmaOver` to `C` of the quotient stack of `G` on `Over S`. This file
proves that they are equivalent.

## Main declarations

* `TauCeti.Stack.quotient.sigmaOverComparison J G`: the comparison `[X/R] ⟶ sigmaOver [X/R]` from
  the quotient stack of the extension to the extension of the quotient stack.
* `TauCeti.Stack.quotient.sigmaOverComparisonObjπIso`: it is compatible with the projections.
* `TauCeti.Stack.quotient.isEquivalence_sigmaOverComparison_app`: it is an equivalence on fibres.
-/

public noncomputable section

universe v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

namespace TauCeti.Stack.quotient

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C] {S : C}
  (G : GroupoidObject.{v} (Over S))
  [(toPseudofunctor.{max (v + 1) u} G).IsPrestack (J.over S)]

/-- The strong transformation from the prestack of the extension `G.sigmaOver` to the extension of
the quotient stack of `G`, which induces `sigmaOverComparison`. -/
def sigmaOverUnit : toPseudofunctor.{max (v + 1) u} G.sigmaOver ⟶
    Pseudofunctor.sigmaOver.{v, max (v + 1) u, v, u} (quotient (J.over S) G) :=
  (sigmaOverToPseudofunctor.{max (v + 1) u} G).equivalenceOfIsEquivalence.inv ≫
    sigmaOver.mapStrongTrans.{v, max (v + 1) u, v, u} (unit (J.over S) G)

/-- On the extension of the prestack of `G`, `sigmaOverUnit` is the extension of the canonical
strong transformation from the prestack of `G` to its quotient stack. -/
def sigmaOverToPseudofunctorCompSigmaOverUnitIso :
    sigmaOverToPseudofunctor.{max (v + 1) u} G ≫ sigmaOverUnit J G ≅
      sigmaOver.mapStrongTrans.{v, max (v + 1) u, v, u} (unit (J.over S) G) :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso
    (sigmaOverToPseudofunctor.{max (v + 1) u} G).equivalenceOfIsEquivalence.unit.symm _ ≪≫ λ_ _

/-- `sigmaOverUnit` is fully faithful on fibres. -/
def fullyFaithfulSigmaOverUnitApp (U : C) :
    ((sigmaOverUnit J G).app (.mk (op U))).toFunctor.FullyFaithful :=
  -- By definition, `sigmaOverUnit` is a composite. By `StrongTrans.comp_app` and
  -- `Cat.Hom.comp_toFunctor`, its component at `U` is the composite of the components of the two
  -- factors. The second one is `sigmaOver.mapFiber` of the unit
  -- (`sigmaOver.mapStrongTrans_app_toFunctor`), whose components are the functors `toObjFunctor`.
  -- All these equalities hold by definition, so the composite below has the stated type.
  (Functor.FullyFaithful.ofFullyFaithful
    ((sigmaOverToPseudofunctor.{max (v + 1) u} G).equivalenceOfIsEquivalence.inv.app
      (.mk (op U))).toFunctor).comp
    (sigmaOver.fullyFaithfulMapFiber.{v, max (v + 1) u, v, u} (unit (J.over S) G) fun a ↦
      Stackification.Obj.fullyFaithfulToObjFunctor.{v} (J.over S)
        (toPseudofunctor.{max (v + 1) u} G) (Over.mk a))

/-- `sigmaOverUnit` is locally essentially surjective. -/
instance isLocallyEssSurj_sigmaOverUnit : (sigmaOverUnit J G).IsLocallyEssSurj J :=
  have : ((sigmaOverToPseudofunctor.{max (v + 1) u} G).equivalenceOfIsEquivalence.inv
      ).IsLocallyEssSurj J := StrongTrans.isLocallyEssSurj_of_essSurj _ fun _ ↦ inferInstance
  have : (sigmaOver.mapStrongTrans.{v, max (v + 1) u, v, u}
      (unit (J.over S) G)).IsLocallyEssSurj J :=
    sigmaOver.isLocallyEssSurj_mapStrongTrans _
  -- By definition, `sigmaOverUnit` is the composite of these two strong transformations.
  StrongTrans.isLocallyEssSurj_comp (J := J)
    (sigmaOverToPseudofunctor.{max (v + 1) u} G).equivalenceOfIsEquivalence.inv
    (sigmaOver.mapStrongTrans.{v, max (v + 1) u, v, u} (unit (J.over S) G))

variable [(toPseudofunctor.{max (v + 1) u} G.sigmaOver).IsPrestack J]
  [(Pseudofunctor.sigmaOver.{v, max (v + 1) u, v, u} (quotient (J.over S) G)).IsStack J]

/-- The comparison from the quotient stack of the extension of `G` to `C` to the extension to `C`
of the quotient stack of `G`. The latter is a stack if the quotient stack of `G` is and `S`
represents a sheaf (`CategoryTheory.Pseudofunctor.isStack_sigmaOver`). -/
def sigmaOverComparison :
    quotient J G.sigmaOver ⟶
      Pseudofunctor.sigmaOver.{v, max (v + 1) u, v, u} (quotient (J.over S) G) :=
  desc J (sigmaOverUnit J G)

/-- The comparison extends `sigmaOverUnit`. -/
def unitCompSigmaOverComparisonIso :
    unit J G.sigmaOver ≫ sigmaOverComparison J G ≅ sigmaOverUnit J G :=
  unitCompDescIso J (sigmaOverUnit J G)

variable {G} in
/-- The comparison is compatible with the projections: it sends the image in the quotient stack of a
section `(a, x)` of the extension of `G`, for `a : T ⟶ S` and an object `x` of `G` over `(T, a)`, to
the pair of `a` and the image of `x`. -/
def sigmaOverComparisonObjπIso {T : C} (a : T ⟶ S) (x : G.X.obj (op (Over.mk a))) :
    ((sigmaOverComparison J G).app (.mk (op T))).toFunctor.obj
        (((π J G.sigmaOver).app (.mk (op T))).toFunctor.obj
          ((ofPresheaf.objEquiv.{max (v + 1) u} (P := G.sigmaOver.X) (op T)).symm ⟨a, x⟩)) ≅
      (sigmaOver.ι.{v, max (v + 1) u, v, u} (quotient (J.over S) G) a).obj
        (((π (J.over S) G).app (.mk (op (Over.mk a)))).toFunctor.obj
          ((ofPresheaf.objEquiv.{max (v + 1) u} (op (Over.mk a))).symm x)) :=
  let y : sigmaOver.Obj (toPseudofunctor.{max (v + 1) u} G) T := ⟨a, ⟨x⟩⟩
  let e := sigmaOverToPseudofunctor.{max (v + 1) u} G
  have hy : (e.app (.mk (op T))).toFunctor.obj y =
      (⟨⟨a, x⟩⟩ : Fiber.{max (v + 1) u} G.sigmaOver (op T)) := by
    rw [sigmaOverToPseudofunctor_app_toFunctor]
    exact congrArg Fiber.mk (sigmaOverFiberFunctor_obj_as y)
  have hπ : ((π J G.sigmaOver).app (.mk (op T))).toFunctor.obj
      ((ofPresheaf.objEquiv.{max (v + 1) u} (P := G.sigmaOver.X) (op T)).symm ⟨a, x⟩) =
        ((unit J G.sigmaOver).app (.mk (op T))).toFunctor.obj
          ((e.app (.mk (op T))).toFunctor.obj y) := by
    rw [hy]
    exact objApp_π J G.sigmaOver _
  -- The two comparisons are components of `2`-cells between composites. The value of a composite of
  -- strong transformations at an object is by definition the iterated value. In the same way, the
  -- value of `mapStrongTrans unit` at `y = (a, ⟨x⟩)` is the pair of `a` and `unit ⟨x⟩ = π x`
  -- (`sigmaOver.mapFiber_obj_base`, `sigmaOver.mapFiber_obj_fiber`). These values occur in the
  -- types of the isomorphisms, so they cannot be rewritten.
  ((sigmaOverComparison J G).app (.mk (op T))).toFunctor.mapIso (eqToIso hπ) ≪≫
    (Cat.Hom.toNatIso (StrongTrans.isoApp (unitCompSigmaOverComparisonIso J G) (.mk (op T)))).app
      ((e.app (.mk (op T))).toFunctor.obj y) ≪≫
    (Cat.Hom.toNatIso (StrongTrans.isoApp (sigmaOverToPseudofunctorCompSigmaOverUnitIso J G)
      (.mk (op T)))).app y

/-- **The quotient stack of the extension of a groupoid object is the extension of its quotient
stack.** -/
instance isEquivalence_sigmaOverComparison_app [(quotient J G.sigmaOver).IsStack J]
    (U : LocallyDiscrete Cᵒᵖ) : ((sigmaOverComparison J G).app U).toFunctor.IsEquivalence :=
  isEquivalence_desc_app J _ (fullyFaithfulSigmaOverUnitApp J G) U.as.unop

end TauCeti.Stack.quotient
