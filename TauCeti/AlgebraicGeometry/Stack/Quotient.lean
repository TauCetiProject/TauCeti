/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.TwoFiberProduct
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Affine.TargetLocal
import TauCeti.AlgebraicGeometry.Stack.Algebraic.OfSmoothAtlas
import TauCeti.AlgebraicGeometry.Stack.Representable.Descent.IsAffineHom
import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence
import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Comp

/-!
# Quotient stacks of groupoids in algebraic spaces and schemes

Let `𝒢 = (X, R, s, t, e, c, i)` be a groupoid object in presheaves of sets on schemes whose
pseudofunctor `T ↦ (X(T), R(T))` is a prestack for the fppf topology, for instance because the
presheaf of arrows `R` is an fppf sheaf. The quotient stack `[X/R]` is the stack in groupoids
`TauCeti.AlgebraicGeometry.StackInGroupoids.quotient 𝒢` on the big fppf site of all schemes, an
instance of the general construction `TauCeti.Stack.quotient`.

If `R` is affine over `X` through the source `s`, with a further property `Q` which satisfies fppf
descent, then `X ⟶ [X/R]` is representable by affine morphisms of schemes with `Q`: it is so after
base change along itself, because `X ×_[X/R] X` is `R`, and `X ⟶ [X/R]` has sections locally for the
fppf topology. If moreover `X` is an algebraic space and `s` is smooth, then `X ⟶ [X/R]` is smooth
and surjective and the composite of an étale atlas `U ⟶ X` with it is a smooth atlas, so that
`[X/R]` is an algebraic stack.

That `s` is affine is used for the effectivity of descent. For a groupoid in algebraic spaces with
`s` and `t` only smooth, or only flat and locally of finite presentation, the quotient stack is
algebraic too (Stacks, Theorem 97.17.2 (06FI)), but the proof needs that fppf sheaves which are fppf
locally algebraic spaces are algebraic spaces; that case is not treated here.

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
* `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.representableProperty_presheaf_π`:
  properties of affine morphisms pass from `s` to `X ⟶ [X/R]`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.quotient.smoothAtlas_comp_π`: étale atlases of `X`
  give smooth atlases of `[X/R]`.
* `TauCeti.AlgebraicGeometry.IsAlgebraicStack.quotient`: the quotient stack is algebraic.

## References

* [Stacks Project, Definition 78.20.1](https://stacks.math.columbia.edu/tag/044Q)
* [Stacks Project, Theorem 94.17.3](https://stacks.math.columbia.edu/tag/04TK)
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

/-- **Properties of affine morphisms pass from the source map to the quotient.** Let `Q` be a
property of affine morphisms of schemes which is stable under base change, local on the target and
satisfies fppf descent. If `s : R ⟶ X` is representable by morphisms of schemes with `Q`, so is the
projection `X ⟶ [X/R]`. -/
theorem representableProperty_presheaf_π {Q : MorphismProperty Scheme.{u}}
    [Q.IsStableUnderBaseChange] [IsZariskiLocalAtTarget Q]
    [Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)] (hQ : Q ≤ @IsAffineHom)
    (hs : Q.presheaf 𝒢.s) :
    RepresentableProperty Q.presheaf (π 𝒢 hX) :=
  twoFiberProduct.representableProperty_presheaf_of_fst_of_le_isAffineHom hQ (π 𝒢 hX) (π 𝒢 hX)
    ((representableProperty_fst_π_iff hX _).2
      ((representableProperty_presheaf_ofSheafMap_iff _).2 hs))

/-- **Smooth atlases of quotient stacks.** Let `𝒢 = (X, R, s, t, e, c, i)` be a groupoid of fppf
sheaves whose source map `s` is representable by smooth affine morphisms of schemes, and let
`a : U ⟶ X` be an étale atlas. The composite `U ⟶ X ⟶ [X/R]` is a smooth atlas. -/
theorem smoothAtlas_comp_π
    (hs : (@Smooth ⊓ @IsAffineHom : MorphismProperty Scheme.{u}).presheaf 𝒢.s) {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ 𝒢.X} (ha : Spaces.EtaleAtlas a) :
    SmoothAtlas ((ofSheafMap (F := Scheme.fppfTopology.yoneda.obj U) (G := ⟨𝒢.X, hX⟩) ⟨a⟩ :
      (ofScheme U).toSchPseudofunctor ⟶ (ofSheaf ⟨𝒢.X, hX⟩).toSchPseudofunctor) ≫ π 𝒢 hX) := by
  -- Instance search does not find the stability properties of intersections of properties, nor
  -- apply Mathlib's locality instances to these properties, so both are supplied by name.
  let P : MorphismProperty Scheme.{u} := @Smooth ⊓ @Surjective
  let Q : MorphismProperty Scheme.{u} := P ⊓ @IsAffineHom
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} := ⟨fun _ _ _ _ ↦ inferInstance⟩
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Smooth) (Q := @RingHom.Smooth)
  have : P.IsStableUnderBaseChange := .inf
  have : P.IsStableUnderComposition := .inf
  have : IsZariskiLocalAtTarget P := .inf _ _
  have : P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := .inf
  have : Q.IsStableUnderBaseChange := .inf
  have : IsZariskiLocalAtTarget Q := .inf _ _
  have : Q.DescendsAlong (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := .inf
  -- The base changes of `s` are surjective because the identities `e : X ⟶ R` are a section of `s`.
  have hs' : Q.presheaf 𝒢.s := MorphismProperty.relative.of_exists fun _ g ↦
    have := hs.rep.isSplitEpi_snd g
    have : Surjective (section_ (hs.rep.snd g) ≫ hs.rep.snd g) := by
      rw [IsSplitEpi.id]; infer_instance
    ⟨_, _, _, hs.rep.isPullback g, ⟨(hs.property_snd g).1, .of_comp (section_ (hs.rep.snd g)) _⟩,
      (hs.property_snd g).2⟩
  have hπ := (representableProperty_presheaf_π hX (Q := Q) inf_le_right hs').of_le
    (MorphismProperty.relative_monotone inf_le_left)
  have ha' : P.presheaf a :=
    ⟨ha.relativelyRepresentable, fun _ _ g _ snd h ↦
      have : Etale snd := ha.etale.property _ _ _ h
      ⟨inferInstance, ha.surjective.property _ _ _ h⟩⟩
  exact .of_presheaf (((representableProperty_presheaf_ofSheafMap_iff _).2 ha').comp hπ)

end quotient

end Quotient

end StackInGroupoids

/-- **Quotient stacks are algebraic.** Let `𝒢 = (X, R, s, t, e, c, i)` be a groupoid in fppf sheaves
on schemes for which `X` is an algebraic space, for instance a scheme, and `s : R ⟶ X` is
representable by smooth affine morphisms of schemes. Then the quotient stack `[X/R]` is an algebraic
stack (the case of an affine source map of Stacks, Theorem 94.17.3 (04TK)). -/
theorem IsAlgebraicStack.quotient (𝒢 : GroupoidObject.{u} Scheme.{u})
    [(toPseudofunctor.{u + 1} 𝒢).IsPrestack Scheme.fppfTopology]
    (hX : Spaces.IsAlgebraicSpace 𝒢.X)
    (hs : (@Smooth ⊓ @IsAffineHom : MorphismProperty Scheme.{u}).presheaf 𝒢.s) :
    IsAlgebraicStack (StackInGroupoids.quotient 𝒢) := by
  obtain ⟨U, a, ha⟩ := hX.exists_etaleAtlas
  exact .of_smoothAtlas (StackInGroupoids.quotient.smoothAtlas_comp_π hX.isSheaf hs ha)

end TauCeti.AlgebraicGeometry
