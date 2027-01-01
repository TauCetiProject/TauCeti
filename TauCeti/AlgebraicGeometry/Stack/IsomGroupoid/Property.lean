/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.IsomGroupoid
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Diagonal
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

/-!
# The groupoid of isomorphisms of a morphism with a representable property

Let `a : U ⟶ X` be a morphism from a scheme to a stack in groupoids, and let `U ×_X U` be the space
of arrows of its groupoid of isomorphisms, with source `s` and target `t`. This file reads
properties of `a` and of the diagonal of `X` on this groupoid, and describes the base change along
`a` of a morphism `W ⟶ U ⟶ X` as a part of `U ×_X U`.

## Main results

* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.prop_isomGroupoid_s`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.prop_isomGroupoid_t`: the source and the target
  have the properties of `a`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.prop_of_comp_eq_isomGroupoid`: the morphism
  `(s, t) : U ×_X U ⟶ U × U` has the properties of the diagonal of `X`.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.representableProperty_fst_ofSheafMap_comp`: the
  properties of the base change of `W ⟶ U ⟶ X` along `a`.
-/

public section

open CategoryTheory Limits Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.Hom

open _root_.AlgebraicGeometry TauCeti.CategoryTheory TauCeti.Stack

universe u

variable {X : StackInGroupoids.{u}} {U : Scheme.{u}}

section

variable (a : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)

/-- The space of arrows of the groupoid of isomorphisms of `a : U ⟶ X` as an fppf sheaf. -/
private noncomputable abbrev arrows : Sheaf Scheme.fppfTopology.{u} (Type u) :=
  -- `ofScheme U` is `ofSheaf (yoneda.obj U)` by definition.
  have := isPrestack_toPseudofunctor_isomGroupoid (U := Scheme.fppfTopology.yoneda.obj U) a
  ⟨(isomGroupoid a).R, (isSheaf_iff_isSheaf_of_type _ _).2
    (GroupoidObject.isSheaf_R.{u + 1} (G := isomGroupoid a)
      ((isSheaf_iff_isSheaf_of_type _ _).1 (Scheme.fppfTopology.yoneda.obj U).property))⟩

/-- The source of the arrows, as a morphism of sheaves. -/
private noncomputable abbrev source : arrows a ⟶ Scheme.fppfTopology.yoneda.obj U :=
  ⟨(isomGroupoid a).s⟩

/-- The target of the arrows, as a morphism of sheaves. -/
private noncomputable abbrev target : arrows a ⟶ Scheme.fppfTopology.yoneda.obj U :=
  ⟨(isomGroupoid a).t⟩

/-- The space of arrows `U ×_X U` presents the 2-fibre product of `a` with itself, after replacing
`a` by an isomorphic morphism. -/
private theorem exists_presentation :
    ∃ (b : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (φ : (ofSheaf (arrows a)).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} b b),
      Nonempty (a ≅ b) ∧ (∀ S, (φ.app S).toFunctor.IsEquivalence) ∧
        φ ≫ twoFiberProduct.fst.{u + 1, u} b b = ofSheafMap (source a) ∧
        φ ≫ twoFiberProduct.snd.{u + 1, u} b b = ofSheafMap (target a) := by
  -- `a` is a strong transformation from the discrete pseudofunctor of `yoneda.obj U` by definition.
  let a' : ofPresheaf.{u + 1} (yoneda.obj U) ⟶ X.toSchPseudofunctor := a
  let ψ := GroupoidObject.isom.toStrongTrans a'
  refine ⟨GroupoidObject.ofObjects (isomGroupoid a) ≫ ψ, GroupoidObject.toTwoFiberProduct ψ,
    ⟨(GroupoidObject.isom.ofObjectsCompToStrongTransIso a').symm⟩,
    fun S ↦ GroupoidObject.isEquivalence_toTwoFiberProduct_app ψ S, ?_, ?_⟩
  · rw [ofSheafMap_def]
    exact StrongTrans.eq_of_iso_of_isDiscrete (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _)
  · rw [ofSheafMap_def]
    exact StrongTrans.eq_of_iso_of_isDiscrete (twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _)

end

variable {P : MorphismProperty SchemePresheaf.{u}}
  {a : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}

/-- If `a : U ⟶ X` has the representable property `P`, the source `U ×_X U ⟶ U` of its groupoid of
isomorphisms has `P`. -/
theorem prop_isomGroupoid_s (ha : RepresentableProperty P a) : P (isomGroupoid a).s := by
  obtain ⟨b, φ, ⟨e⟩, _, hs, -⟩ := exists_presentation a
  exact ((representableProperty_iff_of_iso e).1 ha).prop b φ (source a) hs

/-- If `a : U ⟶ X` has the representable property `P`, the target `U ×_X U ⟶ U` of its groupoid of
isomorphisms has `P`. -/
theorem prop_isomGroupoid_t (ha : RepresentableProperty P a) : P (isomGroupoid a).t := by
  obtain ⟨b, φ, ⟨e⟩, _, -, ht⟩ := exists_presentation a
  refine ((representableProperty_iff_of_iso e).1 ha).prop b
    (φ ≫ twoFiberProduct.swap.{u + 1, u} b b) (target a) (ht ▸ ?_)
  exact StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
    whiskerLeftIso φ (twoFiberProduct.swapCompFst.{u + 1, u} b b))

/-- If the diagonal of `X` has the representable property `P`, the morphism
`(s, t) : U ×_X U ⟶ U × U` given by the source and the target of the groupoid of isomorphisms of
`a : U ⟶ X` has `P`. -/
theorem prop_of_comp_eq_isomGroupoid
    (hX : RepresentableProperty P (diagonal X))
    {α : (isomGroupoid a).R ⟶ yoneda.obj (U ⨯ U)}
    (h₁ : α ≫ yoneda.map prod.fst = (isomGroupoid a).s)
    (h₂ : α ≫ yoneda.map prod.snd = (isomGroupoid a).t) : P α := by
  obtain ⟨b, φ, -, _, hs, ht⟩ := exists_presentation a
  -- `κ` is the comparison of the base change of the diagonal along `(b, b)` with `U ×_X U`.
  let κ := ofProdMapDiagonal b b
  let E := κ.equivalenceOfIsEquivalence
  have := E.isEquivalence_inv_app
  let f := twoFiberProduct.fst.{u + 1, u} (prodMap b b) (diagonal X)
  obtain ⟨β, hβ⟩ := exists_ofSheafMap_eq (F := arrows a)
    (G := Scheme.fppfTopology.yoneda.obj (U ⨯ U))
    ((φ ≫ E.inv) ≫ f)
  have key {r : twoFiberProduct.{u + 1, u} b b ⟶ (ofScheme U).toSchPseudofunctor}
      {m : U ⨯ U ⟶ U} {γ : arrows a ⟶ Scheme.fppfTopology.yoneda.obj U}
      (hr : κ ≫ r ≅ f ≫ ofSheafMap (Scheme.fppfTopology.yoneda.map m))
      (hγ : φ ≫ r = ofSheafMap γ) : β ≫ Scheme.fppfTopology.yoneda.map m = γ := by
    refine ofSheafMap_injective (StrongTrans.eq_of_iso_of_isDiscrete ?_)
    -- After the rewrites, the two sides differ only in writing `ofScheme (U ⨯ U)` and `ofScheme U`
    -- as `ofSheaf` of the represented sheaves, which is the definition of `ofScheme`.
    exact ofSheafMapComp _ _ ≪≫ eqToIso (by rw [StrongTrans.vcomp_eq_comp, ← hβ]; rfl) ≪≫
      α_ (φ ≫ E.inv) f _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso φ (whiskerLeftIso E.inv hr.symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso E.counit r ≪≫ λ_ r) ≪≫ eqToIso hγ
  have hα : β.hom = α := by
    have h₁' := (Sheaf.hom_ext_iff.1 (key (ofProdMapDiagonalCompFst b b) hs)).trans h₁.symm
    have h₂' := (Sheaf.hom_ext_iff.1 (key (ofProdMapDiagonalCompSnd b b) ht)).trans h₂.symm
    ext T x
    refine prod.hom_ext ?_ ?_
    · simpa using congr($(h₁').app T x)
    · simpa using congr($(h₂').app T x)
  rw [← hα]
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : ((φ ≫ E.inv).app S).toFunctor.IsEquivalence :=
    StrongTrans.isEquivalence_comp_app φ E.inv S
  exact ((representableProperty_iff P _).1 hX).2 (prodMap b b) (φ ≫ E.inv) β this hβ

/-- The base change of `W ⟶ U ⟶ X` along `U ⟶ X` is presented by `W ×_U (U ×_X U)`, by the pasting
law. -/
private theorem exists_presentation_fst {W : Scheme.{u}} (i : W ⟶ U)
    {b : (ofScheme U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (φ : (ofSheaf (arrows a)).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} b b)
    [hφ : ∀ S, (φ.app S).toFunctor.IsEquivalence]
    (hs : φ ≫ twoFiberProduct.fst.{u + 1, u} b b = ofSheafMap (source a))
    (ht : φ ≫ twoFiberProduct.snd.{u + 1, u} b b = ofSheafMap (target a)) :
    ∃ κ : (ofSheaf (pullback (Scheme.fppfTopology.yoneda.map i) (source a))).toSchPseudofunctor ⟶
        twoFiberProduct.{u + 1, u} b ((ofSheafMap (Scheme.fppfTopology.yoneda.map i) :
          (ofScheme W).toSchPseudofunctor ⟶ (ofScheme U).toSchPseudofunctor) ≫ b),
      (∀ S, (κ.app S).toFunctor.IsEquivalence) ∧
        Nonempty (κ ≫ twoFiberProduct.fst.{u + 1, u} b _ ≅
          ofSheafMap (pullback.snd (Scheme.fppfTopology.yoneda.map i) (source a) ≫ target a)) := by
  let i' : (ofScheme W).toSchPseudofunctor ⟶ (ofScheme U).toSchPseudofunctor :=
    ofSheafMap (Scheme.fppfTopology.yoneda.map i)
  have sq := IsPullback.of_hasPullback (Scheme.fppfTopology.yoneda.map i) (source a)
  let e₁ := ofSheafMapCompIsoOfEq sq.w
  let κ₁ : (ofSheaf (pullback (Scheme.fppfTopology.yoneda.map i) (source a))).toSchPseudofunctor ⟶
      twoFiberProduct.{u + 1, u} i' (ofSheafMap (source a)) :=
    twoFiberProduct.lift.{u + 1, u} _ _ _ _ e₁
  let κ₂ := twoFiberProduct.mapRight.{u + 1, u} i' φ (eqToIso hs.symm)
  let κ₃ := twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} b b i'
  let κ₄ := twoFiberProduct.swap.{u + 1, u} (i' ≫ b) b
  refine ⟨κ₁ ≫ κ₂ ≫ κ₃ ≫ κ₄, fun S ↦ ?_, ⟨?_⟩⟩
  · have h₁ : (κ₁.app S).toFunctor.IsEquivalence :=
      (isPullback_iff_isEquivalence_lift_ofSheafMap_app e₁).1 sq S.as.unop
    have h₂ : (κ₂.app S).toFunctor.IsEquivalence :=
      twoFiberProduct.isEquivalence_mapRight_app.{u + 1, u} i' φ _ S
    have h₃ := twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app.{u + 1, u} b b i' S
    have h₄ := twoFiberProduct.isEquivalence_swap_app.{u + 1, u} (i' ≫ b) b S
    have h₃₄ := StrongTrans.isEquivalence_comp_app κ₃ κ₄ S
    have h₂₄ := StrongTrans.isEquivalence_comp_app κ₂ (κ₃ ≫ κ₄) S
    exact StrongTrans.isEquivalence_comp_app κ₁ (κ₂ ≫ κ₃ ≫ κ₄) S
  · -- Move the projection through the comparisons: `κ₄` swaps the projections, `κ₃` is the pasting
    -- law, `κ₂` is `φ` on the second factor, and `κ₁` is given by the projections of the pullback.
    exact α_ _ _ _ ≪≫ whiskerLeftIso κ₁ (α_ _ _ _ ≪≫ whiskerLeftIso κ₂ (α_ _ _ _ ≪≫
      whiskerLeftIso κ₃ (twoFiberProduct.swapCompFst _ _) ≪≫
        twoFiberProduct.pullbackRightPullbackFstCompSnd _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (twoFiberProduct.mapRightCompSnd _ _ _) _ ≪≫
          α_ _ _ _ ≪≫ whiskerLeftIso _ (eqToIso ht)) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (twoFiberProduct.liftCompSnd _ _ _ _ _) _ ≪≫
        eqToIso (StrongTrans.vcomp_eq_comp _ _).symm ≪≫ (ofSheafMapComp _ _).symm

/-- Let `i : W ⟶ U` be a morphism of schemes. The base change of `W ⟶ U ⟶ X` along `a : U ⟶ X` is
the space `W ×_U (U ×_X U)` of the arrows of the groupoid of isomorphisms of `a` with source in `W`,
mapping to `U` by the target. So the base change has the representable property `P` if this morphism
of algebraic spaces has `P`. -/
theorem representableProperty_fst_ofSheafMap_comp [P.RespectsIso] [Spaces.IsTestedOnSchemes P]
    (hR : Spaces.IsAlgebraicSpace (isomGroupoid a).R) {W : Scheme.{u}} (i : W ⟶ U)
    (h : P (pullback.snd (yoneda.map i) (isomGroupoid a).s ≫ (isomGroupoid a).t)) :
    RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} a
      ((ofSheafMap (Scheme.fppfTopology.yoneda.map i) :
        (ofScheme W).toSchPseudofunctor ⟶ (ofScheme U).toSchPseudofunctor) ≫ a)) := by
  obtain ⟨b, φ, ⟨e⟩, _, hs, ht⟩ := exists_presentation a
  obtain ⟨κ, _, ⟨η⟩⟩ := exists_presentation_fst i φ hs ht
  have sq : IsPullback (pullback.fst (Scheme.fppfTopology.yoneda.map i) (source a)).hom
      (pullback.snd (Scheme.fppfTopology.yoneda.map i) (source a)).hom (yoneda.map i)
      (isomGroupoid a).s :=
    (IsPullback.of_hasPullback (Scheme.fppfTopology.yoneda.map i) (source a)).map
      (sheafToPresheaf Scheme.fppfTopology (Type u))
  let π := pullback.snd (Scheme.fppfTopology.yoneda.map i) (source a) ≫ target a
  have hQ : Spaces.IsAlgebraicSpace
      (pullback (Scheme.fppfTopology.yoneda.map i) (source a)).obj :=
    Spaces.isAlgebraicSpace_of_isPullback sq (.yoneda_obj W) hR
      (Spaces.IsAlgebraicSpace.yoneda_obj U).isSheaf
      (Spaces.IsAlgebraicSpace.yoneda_obj U).representableDiagonal
  have hπ : P π.hom := by
    have : π.hom = sq.isoPullback.hom ≫
        pullback.snd (yoneda.map i) (isomGroupoid a).s ≫ (isomGroupoid a).t := by
      rw [sq.isoPullback_hom_snd_assoc]
      -- The composite of `π` in sheaves is the composite of presheaves by definition. No rewrite
      -- closes the goal: the middle objects are `(Scheme.fppfTopology.yoneda.obj U).obj` and
      -- `yoneda.obj U`, which are equal only by unfolding the sheaf Yoneda embedding.
      rfl
    exact this ▸ (P.cancel_left_of_respectsIso sq.isoPullback.hom _).2 h
  have hb := (representableProperty_iff_of_sourceEquiv κ η.symm).1
    ((representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hQ (.yoneda_obj U) π).2 hπ)
  -- Replace the two occurrences of `b` by `a`.
  exact (representableProperty_fst_iff_of_iso e _).2 ((representableProperty_iff_of_sourceEquiv
    (twoFiberProduct.mapRight.{u + 1, u} b (𝟙 _) (whiskerLeftIso _ e.symm ≪≫ (λ_ _).symm))
    (twoFiberProduct.mapRightCompFst _ _ _).symm).1 hb)

end TauCeti.AlgebraicGeometry.StackInGroupoids.Hom
