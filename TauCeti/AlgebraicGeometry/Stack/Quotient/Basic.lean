/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.AlgebraicGeometry.Stack.OfSheaf
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.TwoFiberProduct
import TauCeti.AlgebraicGeometry.AlgebraicSpace.AtlasRelation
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
* `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.isAlgebraicSpace_R`: if `X` is an fppf sheaf
  and `s` has a property étale locally, for example if `s` is flat, then `R` is an algebraic space.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.arrowIso`: the 2-cell `π ∘ s ≅ π ∘ t`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.toTwoFiberProduct`: the comparison
  `R ⟶ X ×_[X/R] X` given by `s`, `t` and `arrowIso`, an equivalence on fibres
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

include hX in
/-- The presheaf of arrows of `𝒢` is an algebraic space if the presheaf of objects is an fppf sheaf
and the source has some property `Q` of morphisms of schemes étale locally, for example if it is
flat: it is a sheaf by `isSheaf_R`, and it has an étale atlas by the definition of `EtaleLocal`. -/
theorem isAlgebraicSpace_R {Q : MorphismProperty Scheme.{u}} (hs : Spaces.EtaleLocal Q 𝒢.s) :
    Spaces.IsAlgebraicSpace 𝒢.R :=
  have ⟨_, _, ha⟩ := hs.exists_etaleAtlas
  .of_etaleAtlas (isSheaf_R hX) ha

section TwoFiberProduct

variable (𝒢)

/-- The invertible modification `π ∘ s ≅ π ∘ t` between the two composites `R ⟶ [X/R]`, given at a
section `r` of `R` by the image of the arrow `r` (`arrowIso_hom_as_app`). -/
noncomputable def arrowIso :
    Iso (C := (ofSheaf ⟨𝒢.R, isSheaf_R hX⟩).toSchPseudofunctor ⟶ (quotient 𝒢).toSchPseudofunctor)
      (ofSheafMap (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.s⟩ ≫ π 𝒢 hX)
      (ofSheafMap (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.t⟩ ≫ π 𝒢 hX) :=
  -- The middle isomorphism has the stated type because `π 𝒢 hX` is `Stack.quotient.π` by
  -- definition (`π_def`).
  eqToIso (congrArg (· ≫ Stack.quotient.π Scheme.fppfTopology 𝒢)
      (ofSheafMap_def (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.s⟩)) ≪≫
    Stack.quotient.arrowIso Scheme.fppfTopology 𝒢 ≪≫
    eqToIso (congrArg (· ≫ Stack.quotient.π Scheme.fppfTopology 𝒢)
      (ofSheafMap_def (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.t⟩).symm)

variable {𝒢} in
/-- For a morphism of sheaves `α : F ⟶ X`, the composite `F ⟶ X ⟶ [X/R]` sends a section `x` of `F`
to the image in the quotient stack of the object `α x` of the prestack of `𝒢`. -/
lemma objApp_ofSheafMap_comp_π {F : Sheaf Scheme.fppfTopology (Type u)} (α : F ⟶ ⟨𝒢.X, hX⟩)
    {T : LocallyDiscrete Scheme.{u}ᵒᵖ} (x : F.obj.obj T.as) :
    Pseudofunctor.StrongTrans.objApp (P := F.obj) (ofSheafMap α ≫ π 𝒢 hX) x =
      ((Stack.quotient.unit Scheme.fppfTopology 𝒢).app T).toFunctor.obj ⟨α.hom.app T.as x⟩ := by
  rw [ofSheafMap_def, π_def]
  -- The value of the composite at `x` is the value of `Stack.quotient.π` at the section `α x`, by
  -- the definitions of the composite and of `ofPresheafMap`.
  exact Stack.quotient.objApp_π Scheme.fppfTopology 𝒢 (α.hom.app T.as x)

/-- The component of `arrowIso` at a section `r` of `R` is the image of the arrow `r` under the
canonical map from the prestack of `𝒢` to the quotient stack. -/
lemma arrowIso_hom_as_app {T : LocallyDiscrete Scheme.{u}ᵒᵖ} (r : 𝒢.R.obj T.as) :
    ((arrowIso 𝒢 hX).hom.as.app T).toNatTrans.app
        ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := 𝒢.R) T.as).symm r) =
      eqToHom (objApp_ofSheafMap_comp_π hX (F := ⟨𝒢.R, isSheaf_R hX⟩) ⟨𝒢.s⟩ r) ≫
        ((Stack.quotient.unit Scheme.fppfTopology 𝒢).app T).toFunctor.map
          (GroupoidObject.arrowObjIso r).hom ≫
        eqToHom (objApp_ofSheafMap_comp_π hX (F := ⟨𝒢.R, isSheaf_R hX⟩) ⟨𝒢.t⟩ r).symm := by
  -- The same for any morphisms `a` and `b` equal to those induced by `s` and `t`.
  have key : ∀ (a b : Pseudofunctor.ofPresheaf.{u + 1} 𝒢.R ⟶ Pseudofunctor.ofPresheaf.{u + 1} 𝒢.X)
      (ha : a = Pseudofunctor.ofPresheafMap 𝒢.s) (hb : b = Pseudofunctor.ofPresheafMap 𝒢.t)
      (h : Pseudofunctor.StrongTrans.objApp (a ≫ Stack.quotient.π Scheme.fppfTopology 𝒢) r =
        ((Stack.quotient.unit Scheme.fppfTopology 𝒢).app T).toFunctor.obj ⟨𝒢.s.app T.as r⟩)
      (h' : Pseudofunctor.StrongTrans.objApp (b ≫ Stack.quotient.π Scheme.fppfTopology 𝒢) r =
        ((Stack.quotient.unit Scheme.fppfTopology 𝒢).app T).toFunctor.obj ⟨𝒢.t.app T.as r⟩),
      ((eqToIso (congrArg (· ≫ Stack.quotient.π Scheme.fppfTopology 𝒢) ha) ≪≫
          Stack.quotient.arrowIso Scheme.fppfTopology 𝒢 ≪≫
          eqToIso (congrArg (· ≫ Stack.quotient.π Scheme.fppfTopology 𝒢) hb.symm)).hom.as.app
            T).toNatTrans.app ((Pseudofunctor.ofPresheaf.objEquiv.{u + 1} T.as).symm r) =
        eqToHom h ≫ ((Stack.quotient.unit Scheme.fppfTopology 𝒢).app T).toFunctor.map
          (GroupoidObject.arrowObjIso r).hom ≫ eqToHom h'.symm := by
    rintro _ _ rfl rfl h h'
    rw [eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.trans_refl]
    refine ((Pseudofunctor.StrongTrans.cellApp_def _ r).symm.trans
      (Stack.quotient.cellApp_arrowIso_hom Scheme.fppfTopology 𝒢 r)).trans ?_
    -- Both `eqToHom`s are identities: the endpoints of `h` and of `h'` agree by definition, by
    -- `Stack.quotient.objApp_π` and the definition of `ofPresheafMap`.
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact key _ _ (ofSheafMap_def (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.s⟩)
    (ofSheafMap_def (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.t⟩)
    (objApp_ofSheafMap_comp_π hX (F := ⟨𝒢.R, isSheaf_R hX⟩) ⟨𝒢.s⟩ r)
    (objApp_ofSheafMap_comp_π hX (F := ⟨𝒢.R, isSheaf_R hX⟩) ⟨𝒢.t⟩ r)

/-- **The arrows of the quotient stack.** The comparison `R ⟶ X ×_[X/R] X`, from the stack in
setoids of the sheaf of arrows of `𝒢`, given by `s`, `t` and the 2-cell `arrowIso`. It is an
equivalence on fibres (`isEquivalence_toTwoFiberProduct_app`), its composites with the projections
are `s` and `t` (`toTwoFiberProductCompFst`, `toTwoFiberProductCompSnd`), and it carries the 2-cell
of the 2-fibre product to `arrowIso` (`whiskerLeft_toTwoFiberProduct_iso_hom`). -/
noncomputable def toTwoFiberProduct : (ofSheaf ⟨𝒢.R, isSheaf_R hX⟩).toSchPseudofunctor ⟶
    Stack.twoFiberProduct.{u + 1, u} (π 𝒢 hX) (π 𝒢 hX) :=
  Stack.twoFiberProduct.lift.{u + 1, u} (π 𝒢 hX) (π 𝒢 hX)
    (ofSheafMap (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.s⟩)
    (ofSheafMap (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.t⟩) (arrowIso 𝒢 hX)

/-- **The arrows are the 2-fibre product of the objects over the quotient**: the comparison
`R ⟶ X ×_[X/R] X` is an equivalence on fibres. -/
instance isEquivalence_toTwoFiberProduct_app (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    ((toTwoFiberProduct 𝒢 hX).app S).toFunctor.IsEquivalence := by
  -- For morphisms equal to those induced by `s` and `t`, the lift is that of the general theorem.
  have key : ∀ (a b : Pseudofunctor.ofPresheaf.{u + 1} 𝒢.R ⟶ Pseudofunctor.ofPresheaf.{u + 1} 𝒢.X)
      (ha : a = Pseudofunctor.ofPresheafMap 𝒢.s) (hb : b = Pseudofunctor.ofPresheafMap 𝒢.t),
      ((Stack.twoFiberProduct.lift.{u + 1, u} (Stack.quotient.π Scheme.fppfTopology 𝒢)
        (Stack.quotient.π Scheme.fppfTopology 𝒢) a b
          (eqToIso (congrArg (· ≫ Stack.quotient.π Scheme.fppfTopology 𝒢) ha) ≪≫
            Stack.quotient.arrowIso Scheme.fppfTopology 𝒢 ≪≫
            eqToIso (congrArg (· ≫ Stack.quotient.π Scheme.fppfTopology 𝒢) hb.symm))).app
              S).toFunctor.IsEquivalence := by
    rintro _ _ rfl rfl
    rw [eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.trans_refl,
      ← Stack.quotient.toTwoFiberProduct_def]
    exact Stack.quotient.isEquivalence_toTwoFiberProduct_app Scheme.fppfTopology 𝒢 S
  exact key _ _ (ofSheafMap_def (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.s⟩)
    (ofSheafMap_def (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.t⟩)

/-- The comparison `R ⟶ X ×_[X/R] X` followed by the first projection is the source map `s`. -/
noncomputable def toTwoFiberProductCompFst :
    toTwoFiberProduct 𝒢 hX ≫ Stack.twoFiberProduct.fst.{u + 1, u} (π 𝒢 hX) (π 𝒢 hX) ≅
      ofSheafMap (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.s⟩ :=
  Stack.twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _

/-- The comparison `R ⟶ X ×_[X/R] X` followed by the second projection is the target map `t`. -/
noncomputable def toTwoFiberProductCompSnd :
    toTwoFiberProduct 𝒢 hX ≫ Stack.twoFiberProduct.snd.{u + 1, u} (π 𝒢 hX) (π 𝒢 hX) ≅
      ofSheafMap (F := ⟨𝒢.R, isSheaf_R hX⟩) (G := ⟨𝒢.X, hX⟩) ⟨𝒢.t⟩ :=
  Stack.twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _

/-- The 2-cell of the 2-fibre product `X ×_[X/R] X`, restricted along the comparison
`R ⟶ X ×_[X/R] X`, is `arrowIso`, up to the identifications `toTwoFiberProductCompFst` and
`toTwoFiberProductCompSnd` of the two projections with `s` and `t`. -/
lemma whiskerLeft_toTwoFiberProduct_iso_hom :
    toTwoFiberProduct 𝒢 hX ◁ (Stack.twoFiberProduct.iso.{u + 1, u} (π 𝒢 hX) (π 𝒢 hX)).hom =
      (α_ _ _ _).inv ≫
        whiskerRight (b := (ofSheaf ⟨𝒢.X, hX⟩).toSchPseudofunctor)
          (c := (quotient 𝒢).toSchPseudofunctor) (toTwoFiberProductCompFst 𝒢 hX).hom (π 𝒢 hX) ≫
        (arrowIso 𝒢 hX).hom ≫
        whiskerRight (b := (ofSheaf ⟨𝒢.X, hX⟩).toSchPseudofunctor)
          (c := (quotient 𝒢).toSchPseudofunctor) (toTwoFiberProductCompSnd 𝒢 hX).inv (π 𝒢 hX) ≫
        (α_ _ _ _).hom :=
  Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} _ _ _ _ _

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
