/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.AlgebraicGeometry.Stack.OfSheaf
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.TwoFiberProduct
import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence

/-!
# Quotient stacks of groupoids in sheaves on schemes

Let `𝒢 = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets on schemes whose
pseudofunctor `T ↦ (X(T), R(T))` is a prestack for the fppf topology, for instance because the
presheaf of arrows `R` is an fppf sheaf. The quotient stack `[X/R]` is the stack in groupoids
`TauCeti.AlgebraicGeometry.StackInGroupoids.quotient 𝒢` on the big fppf site of all schemes, an
instance of the general construction `TauCeti.Stack.quotient`. If `X` is an fppf sheaf, then the
projection `X ⟶ [X/R]` has sections locally for the fppf topology, and `X ×_[X/R] X` is `R`.

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient`: the quotient stack `[X/R]`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.π`: the projection `X ⟶ [X/R]`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.toTwoFiberProduct`: the comparison
  `R ⟶ X ×_[X/R] X`, an equivalence on fibres
  (`TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.isEquivalence_toTwoFiberProduct_app`) whose
  composites with the projections are `s` and `t`
  (`TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.toTwoFiberProductCompFst`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.toTwoFiberProductCompSnd`).
* `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.representableProperty_fst_π_iff`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.representableProperty_snd_π_iff`: the
  projections of `X ×_[X/R] X` have the representable properties of `s` and `t`.

## References

* [Stacks Project, Definition 78.20.1](https://stacks.math.columbia.edu/tag/044Q)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory (GroupoidObject)
open TauCeti.CategoryTheory.GroupoidObject (toPseudofunctor)

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace StackInGroupoids

section Quotient

variable (𝒢 : GroupoidObject.{u} Scheme.{u})
  [(toPseudofunctor.{u + 1} 𝒢).IsPrestack Scheme.fppfTopology]

/-- **The quotient stack** `[X/R]` of a groupoid object `𝒢 = (X, R, s, t, e, c, i)` in presheaves of
sets on schemes whose pseudofunctor `T ↦ (X(T), R(T))` is a prestack for the fppf topology, for
instance because `R` is a sheaf (`GroupoidObject.isPrestack_toPseudofunctor`): the stack in
groupoids on the big fppf site of all schemes associated with this prestack (Stacks, Definition
78.20.1 (044Q)). -/
@[stacks 044Q, expose, simps! toSchPseudofunctor]
noncomputable def quotient : StackInGroupoids.{u} where
  toSchPseudofunctor := Stack.quotient Scheme.fppfTopology 𝒢
  isGroupoid _ := inferInstance
  isStack := Stack.isStack_stackification _ _ fun _ _ hR ↦
    Precoverage.exists_ofArrows_le_of_mem_toGrothendieck _ hR

namespace quotient

variable (hX : Presheaf.IsSheaf Scheme.fppfTopology 𝒢.X)

/-- The projection `X ⟶ [X/R]` from the sheaf of objects of `𝒢` to the quotient stack. -/
noncomputable def π : Hom (ofSheaf ⟨𝒢.X, hX⟩) (quotient 𝒢) :=
  Stack.quotient.π Scheme.fppfTopology 𝒢

/-- The projection to the quotient stack is that of the general construction. -/
lemma π_def : π 𝒢 hX = Stack.quotient.π Scheme.fppfTopology 𝒢 :=
  (rfl)

/-- Every object of the quotient stack comes fppf locally from a section of `X`. -/
instance isLocallyEssSurj_π : (π 𝒢 hX).IsLocallyEssSurj Scheme.fppfTopology :=
  Stack.quotient.isLocallyEssSurj_π Scheme.fppfTopology 𝒢

variable {𝒢}

include hX in
/-- The presheaf of arrows of `𝒢` is an fppf sheaf if the presheaf of objects is, because the
pseudofunctor of `𝒢` is a prestack. -/
lemma isSheaf_R : Presheaf.IsSheaf Scheme.fppfTopology 𝒢.R :=
  (isSheaf_iff_isSheaf_of_type _ _).2
    (GroupoidObject.isSheaf_R.{u + 1} ((isSheaf_iff_isSheaf_of_type _ _).1 hX))

section TwoFiberProduct

variable (𝒢)

/-- **The arrows of the quotient stack.** The comparison `R ⟶ X ×_[X/R] X`, from the stack in
setoids of the sheaf of arrows of `𝒢`. It is an equivalence on fibres
(`isEquivalence_toTwoFiberProduct_app`) and its composites with the projections are `s` and `t`
(`toTwoFiberProductCompFst`, `toTwoFiberProductCompSnd`). -/
noncomputable def toTwoFiberProduct : (ofSheaf ⟨𝒢.R, isSheaf_R hX⟩).toSchPseudofunctor ⟶
    Stack.twoFiberProduct.{u + 1, u} (π 𝒢 hX) (π 𝒢 hX) :=
  -- By definition, `π 𝒢 hX` is the projection `Stack.quotient.π` (`π_def`) and the pseudofunctor of
  -- `ofSheaf F` is `ofPresheaf F.obj` (`ofSheaf_toSchPseudofunctor`), which identifies the types.
  Stack.quotient.toTwoFiberProduct Scheme.fppfTopology 𝒢

/-- **The arrows are the 2-fibre product of the objects over the quotient**: the comparison
`R ⟶ X ×_[X/R] X` is an equivalence on fibres. -/
instance isEquivalence_toTwoFiberProduct_app (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((toTwoFiberProduct 𝒢 hX).app S).toFunctor.IsEquivalence :=
  Stack.quotient.isEquivalence_toTwoFiberProduct_app Scheme.fppfTopology 𝒢 S

/-- The comparison `R ⟶ X ×_[X/R] X` followed by the first projection is the source map `s`. -/
noncomputable def toTwoFiberProductCompFst :
    toTwoFiberProduct 𝒢 hX ≫ Stack.twoFiberProduct.fst.{u + 1, u} (π 𝒢 hX) (π 𝒢 hX) ≅
      ofSheafMap (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.s⟩ := by
  refine whiskerRightIso (eqToIso (Stack.quotient.toTwoFiberProduct_def Scheme.fppfTopology 𝒢)) _ ≪≫
    Stack.twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _ ≪≫ eqToIso ?_
  exact (ofSheafMap_def (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.s⟩).symm

/-- The comparison `R ⟶ X ×_[X/R] X` followed by the second projection is the target map `t`. -/
noncomputable def toTwoFiberProductCompSnd :
    toTwoFiberProduct 𝒢 hX ≫ Stack.twoFiberProduct.snd.{u + 1, u} (π 𝒢 hX) (π 𝒢 hX) ≅
      ofSheafMap (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.t⟩ := by
  refine whiskerRightIso (eqToIso (Stack.quotient.toTwoFiberProduct_def Scheme.fppfTopology 𝒢)) _ ≪≫
    Stack.twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _ ≪≫ eqToIso ?_
  exact (ofSheafMap_def (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.t⟩).symm

end TwoFiberProduct

/-- **The base change of `X ⟶ [X/R]` along itself is `s : R ⟶ X`.** So the first projection
`X ×_[X/R] X ⟶ X` has the representable property `P` exactly when `s` induces a morphism of stacks
with this property. -/
theorem representableProperty_fst_π_iff (P : MorphismProperty SchemePresheaf.{u}) :
    RepresentableProperty P (Stack.twoFiberProduct.fst.{u + 1, u} (π 𝒢 hX) (π 𝒢 hX)) ↔
      RepresentableProperty P
        (ofSheafMap (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.s⟩) :=
  (representableProperty_iff_of_sourceEquiv (toTwoFiberProduct 𝒢 hX)
    (toTwoFiberProductCompFst 𝒢 hX).symm).symm

/-- The second projection `X ×_[X/R] X ⟶ X` has the representable property `P` exactly when the
target map `t : R ⟶ X` induces a morphism of stacks with this property. -/
theorem representableProperty_snd_π_iff (P : MorphismProperty SchemePresheaf.{u}) :
    RepresentableProperty P (Stack.twoFiberProduct.snd.{u + 1, u} (π 𝒢 hX) (π 𝒢 hX)) ↔
      RepresentableProperty P
        (ofSheafMap (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.t⟩) :=
  (representableProperty_iff_of_sourceEquiv (toTwoFiberProduct 𝒢 hX)
    (toTwoFiberProductCompSnd 𝒢 hX).symm).symm

end quotient

end Quotient

end StackInGroupoids

end TauCeti.AlgebraicGeometry
