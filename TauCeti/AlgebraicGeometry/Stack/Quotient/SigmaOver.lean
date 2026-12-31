/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Quotient.Action
public import TauCeti.AlgebraicGeometry.Stack.Quotient.Over
public import TauCeti.AlgebraicGeometry.Stack.SigmaOver
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.Action
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient.SigmaOver

/-!
# The two quotient stacks of a group scheme action

Let `G` be a group scheme over `S` acting on a scheme `X` over `S`. There are two constructions of
the quotient stack: `CategoryTheory.Over.actionQuotient G X`, a stack on schemes over `S`, and
`TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient G X`, a stack in groupoids on all
schemes. This file proves that the second is equivalent to the extension of the first to all
schemes, whose objects over `T` are the pairs of a morphism `T ⟶ S` and an object of the first
over it. So an object of `[X/G]` over `T` has, for the corresponding morphism `T ⟶ S`, the torsor of
lifts along `X ⟶ [X/G]` that `CategoryTheory.ModObj.actionQuotient.liftTorsor` attaches to an object
of the first stack. The equivalence holds for every group scheme `G` over `S`; `[X/G]` is an
algebraic stack if `G` is smooth and affine over `S`
(`TauCeti.AlgebraicGeometry.IsAlgebraicStack.actionQuotient`).

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient`:

* `toSigmaOver`: the comparison from `[X/G]` to the extension
  `CategoryTheory.Pseudofunctor.sigmaOver` of `CategoryTheory.Over.actionQuotient G X`.
* `equivalenceSigmaOver`: it is an equivalence.
* `toSigmaOverObjπIso`, `πCompToSigmaOverIso`: it is compatible with the projections from `X`.

## References

* [Stacks Project, Definition 78.20.1](https://stacks.math.columbia.edu/tag/044Q)
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans MonObj

universe u

open _root_.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient

variable {S : Scheme.{u}} (G : Grp (Over S)) (X : Over S) [ModObj G.X X]

/-- The extension to all schemes of the quotient stack of an action on the big fppf site of `S` is
a stack. -/
instance isStack_sigmaOver_overActionQuotient :
    (Pseudofunctor.sigmaOver.{u, u + 1, u, u + 1}
      (CategoryTheory.Over.actionQuotient G.X X)).IsStack Scheme.fppfTopology :=
  Pseudofunctor.isStack_sigmaOver.{u, u + 1, u, u + 1} (J := Scheme.fppfTopology) _
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

/-- The extension to all schemes of the quotient stack on schemes over `S` of the action groupoid of
the functors of points is a stack. -/
instance isStack_sigmaOver_quotient_yonedaActionGroupoid :
    (Pseudofunctor.sigmaOver.{u, u + 1, u, u + 1} (Stack.quotient (Scheme.fppfTopology.over S)
      (Stack.quotient.yonedaActionGroupoid (Scheme.fppfTopology.over S) G X))).IsStack
        Scheme.fppfTopology :=
  Pseudofunctor.isStack_sigmaOver.{u, u + 1, u, u + 1} (J := Scheme.fppfTopology) _
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

/-- The comparison from `[X/G]` to the extension to all schemes of the quotient stack
`CategoryTheory.Over.actionQuotient G X` on schemes over `S`. -/
noncomputable def toSigmaOver : (actionQuotient G X).toSchPseudofunctor ⟶
    Pseudofunctor.sigmaOver.{u, u + 1, u, u + 1} (CategoryTheory.Over.actionQuotient G.X X) :=
  Stack.quotient.sigmaOverComparison Scheme.fppfTopology
      (Stack.quotient.yonedaActionGroupoid (Scheme.fppfTopology.over S) G X) ≫
    Pseudofunctor.sigmaOver.mapStrongTrans.{u, u + 1, u, u + 1}
      (Stack.quotient.toActionQuotient (Scheme.fppfTopology.over S) G X)

/-- The definition of `toSigmaOver`. -/
lemma toSigmaOver_def : toSigmaOver G X =
    Stack.quotient.sigmaOverComparison Scheme.fppfTopology
        (Stack.quotient.yonedaActionGroupoid (Scheme.fppfTopology.over S) G X) ≫
      Pseudofunctor.sigmaOver.mapStrongTrans.{u, u + 1, u, u + 1}
        (Stack.quotient.toActionQuotient (Scheme.fppfTopology.over S) G X) :=
  (rfl)

/-- The comparison `toSigmaOver` is an equivalence on fibres. -/
instance isEquivalence_toSigmaOver_app (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((toSigmaOver G X).app T).toFunctor.IsEquivalence := by
  have : (Stack.quotient Scheme.fppfTopology (Stack.quotient.yonedaActionGroupoid
      (Scheme.fppfTopology.over S) G X).sigmaOver).IsStack Scheme.fppfTopology :=
    (actionQuotient G X).isStack
  rw [toSigmaOver_def]
  -- The first component is typed with fibres of `Stack.quotient`, which are those of `[X/G]` by
  -- definition only, so instance search does not find it.
  exact @Pseudofunctor.StrongTrans.isEquivalence_comp_app _ _ _ _ _ _ _ T
    (Stack.quotient.isEquivalence_sigmaOverComparison_app Scheme.fppfTopology
      (Stack.quotient.yonedaActionGroupoid (Scheme.fppfTopology.over S) G X) T) inferInstance

/-- **Comparison of the two quotient stacks.** The quotient stack `[X/G]` over all schemes is
equivalent to the extension to all schemes of the quotient stack
`CategoryTheory.Over.actionQuotient G X` on schemes over `S`. -/
noncomputable def equivalenceSigmaOver :
    Bicategory.Equivalence (actionQuotient G X).toSchPseudofunctor
      (Pseudofunctor.sigmaOver.{u, u + 1, u, u + 1} (CategoryTheory.Over.actionQuotient G.X X)) :=
  (toSigmaOver G X).equivalenceOfIsEquivalence

/-- The forward morphism of `equivalenceSigmaOver` is `toSigmaOver`. -/
@[simp]
lemma equivalenceSigmaOver_hom : (equivalenceSigmaOver G X).hom = toSigmaOver G X :=
  (rfl)

variable {G X} in
/-- The comparison `toSigmaOver` is compatible with the projections: it sends the image in `[X/G]`
of a morphism `f : T ⟶ X` to the pair of the composite `T ⟶ S` and the image of `f`, viewed as a
morphism over `S`, in `CategoryTheory.Over.actionQuotient G X`. -/
noncomputable def toSigmaOverObjπIso {T : Scheme.{u}} (f : T ⟶ X.left) :
    ((toSigmaOver G X).app (.mk (op T))).toFunctor.obj
        (((π G X).app (.mk (op T))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X.left) (op T)).symm f)) ≅
      (Pseudofunctor.sigmaOver.ι.{u, u + 1, u, u + 1} (CategoryTheory.Over.actionQuotient G.X X)
        (f ≫ X.hom)).obj
          (((ModObj.actionQuotient.π (Scheme.fppfTopology.over S) (G := G.X) (X := X)).app
            (.mk (op (Over.mk (f ≫ X.hom))))).toFunctor.obj
              ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X) (op _)).symm
                (Over.homMk f))) :=
  let J := Scheme.fppfTopology.over S
  let x : (Stack.quotient.yonedaActionGroupoid J G X).X.obj (op (Over.mk (f ≫ X.hom))) :=
    (GrothendieckTopology.uliftYonedaMulActionSheafSectionEquiv G X _).symm (Over.homMk f)
  let 𝒢 := (Stack.quotient.yonedaActionGroupoid J G X).sigmaOver
  -- The projection `π G X` sends `f` to the image `z` of the pair `(f ≫ X.hom, x)`.
  let z := ((Stack.quotient.π Scheme.fppfTopology 𝒢).app (.mk (op T))).toFunctor.obj
    ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := 𝒢.X) (op T)).symm ⟨f ≫ X.hom, x⟩)
  have hf : ((π G X).app (.mk (op T))).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X.left) (op T)).symm f) = z := by
    rw [π_def, sheafActionQuotient.π_def, quotient.π_def]
    exact congrArg ((Stack.quotient.π Scheme.fppfTopology 𝒢).app (.mk (op T))).toFunctor.obj
      (ofSchemeToObjects_app_toFunctor_obj G X f)
  let T' : LocallyDiscrete (Over S)ᵒᵖ := .mk (op (Over.mk (f ≫ X.hom)))
  let x' := (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} T'.as).symm x
  have hx : ((Pseudofunctor.ofPresheafMap.{u + 1} (Stack.quotient.uliftYonedaToYoneda J G X)).app
      T').toFunctor.obj x' =
        (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X) T'.as).symm
          (Over.homMk f) := by
    refine (Pseudofunctor.ofPresheafMap_app_toFunctor_obj_objEquiv_symm.{u + 1} _ _).trans
      (congrArg _ ?_)
    exact (Stack.quotient.uliftYonedaToYoneda_app_apply J G X T'.as x).trans
      (Equiv.apply_symm_apply _ _)
  -- By definition, the value of the composite in `toSigmaOver_def` is the iterated value, and that
  -- of `mapStrongTrans` at a pair is taken in the second entry (`sigmaOver.mapFiber_obj_fiber`).
  -- These values occur in the types of the isomorphisms, so they cannot be rewritten.
  ((toSigmaOver G X).app (.mk (op T))).toFunctor.mapIso (eqToIso hf) ≪≫
    eqToIso (congrArg (fun κ ↦ (κ.app (.mk (op T))).toFunctor.obj z) (toSigmaOver_def G X)) ≪≫
    (((Pseudofunctor.sigmaOver.mapStrongTrans.{u, u + 1, u, u + 1}
      (Stack.quotient.toActionQuotient J G X)).app (.mk (op T))).toFunctor.mapIso
        (Stack.quotient.sigmaOverComparisonObjπIso Scheme.fppfTopology (f ≫ X.hom) x)) ≪≫
    (Pseudofunctor.sigmaOver.ι.{u, u + 1, u, u + 1} (CategoryTheory.Over.actionQuotient G.X X)
      (f ≫ X.hom)).mapIso
        (Stack.twoFiberProduct.liftIso.{u + 1, u} _ _ _ _
            (Stack.quotient.πCompToActionQuotientIso J G X) T' x' ≪≫
          ((ModObj.actionQuotient.π J).app T').toFunctor.mapIso (eqToIso hx))

/-- The composite of the projection `X ⟶ [X/G]` with `toSigmaOver` is the extension to all schemes
of the projection to `CategoryTheory.Over.actionQuotient G X`, restricted along the morphism from
the scheme `X` to the extension of its stack of points over `S` given by the structure morphism and
the identity of `X`. By the 2-Yoneda lemma, it is determined by its value at the identity of `X`,
which is `toSigmaOverObjπIso (𝟙 X.left)` (`πCompToSigmaOverIso_hom_as_app_id`). -/
noncomputable def πCompToSigmaOverIso : π G X ≫ toSigmaOver G X ≅
    Pseudofunctor.yonedaPullbackObj.{u + 1}
        (Pseudofunctor.sigmaOver.{u, u + 1, u, u + 1}
          (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj X))) X.left
        ⟨X.hom, (Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X) (op X)).symm (𝟙 X)⟩ ≫
      Pseudofunctor.sigmaOver.mapStrongTrans.{u, u + 1, u, u + 1}
        (ModObj.actionQuotient.π (Scheme.fppfTopology.over S) (G := G.X) (X := X)) :=
  (Pseudofunctor.yonedaEquiv.{u + 1} _ X.left).fullyFaithfulFunctor.preimageIso
    (toSigmaOverObjπIso (G := G) (𝟙 X.left) ≪≫
      eqToIso (Pseudofunctor.sigmaOver.ι_obj_app_obj_homMk_id.{u + 1, u, u + 1} _))

/-- The value of `πCompToSigmaOverIso` at the identity of `X` is `toSigmaOverObjπIso (𝟙 X.left)`. -/
@[simp]
lemma πCompToSigmaOverIso_hom_as_app_id :
    ((πCompToSigmaOverIso G X).hom.as.app (.mk (op X.left))).toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj X.left) (op X.left)).symm
          (𝟙 X.left)) =
      (toSigmaOverObjπIso (G := G) (𝟙 X.left)).hom ≫
        eqToHom (Pseudofunctor.sigmaOver.ι_obj_app_obj_homMk_id.{u + 1, u, u + 1} _) :=
  (Pseudofunctor.yonedaEquiv.{u + 1} _ X.left).fullyFaithfulFunctor.map_preimage _

end TauCeti.AlgebraicGeometry.StackInGroupoids.actionQuotient
