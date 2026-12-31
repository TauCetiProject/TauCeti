/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.FinitePresentation
public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Diagonal
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Fpqc.Local
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Smooth
import TauCeti.AlgebraicGeometry.Stack.FullyFaithful
import TauCeti.AlgebraicGeometry.Stack.Representable.Cancel

/-!
# The diagonal of an algebraic stack is locally of finite type

The diagonal of an algebraic stack `X` is locally of finite type. For a smooth atlas `U ⟶ X`, the
projection `U ×_X U ⟶ U` is smooth, so `U ×_X U ⟶ U × U` is locally of finite type, and this is the
base change of the diagonal of `X` along the smooth cover `U × U ⟶ X × X`.

Let `x : T ⟶ X` be a section of a morphism `q : X ⟶ T` to a scheme. The projections of `T ×_X T` to
`T` agree, so `T ×_X T ⟶ T × T` factors through the diagonal of `T`, and the projection
`T ×_X T ⟶ T` is a base change of the diagonal of `X`. For instance, if `X` is the classifying stack
of a group `G` over `T`, the projection is `G ⟶ T`.

## Main results

* `TauCeti.AlgebraicGeometry.IsAlgebraicStack.locallyOfFiniteTypeSpace_diagonal`: the diagonal of
  an algebraic stack is locally of finite type.
* `TauCeti.AlgebraicGeometry.twoFiberProduct_fst_eq_snd_of_section`,
  `TauCeti.AlgebraicGeometry.RepresentableProperty.fst_of_diagonal_of_section`: the statements on
  sections.
-/

public section

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

variable {X : StackInGroupoids.{u}}

/-- **The diagonal of an algebraic stack is locally of finite type.** -/
theorem IsAlgebraicStack.locallyOfFiniteTypeSpace_diagonal (hX : IsAlgebraicStack X) :
    RepresentableProperty Spaces.LocallyOfFiniteTypeSpace (StackInGroupoids.diagonal X) := by
  obtain ⟨U, a, ha⟩ := hX.atlas
  -- `U ×_X U ⟶ U × U ⟶ U` is smooth, so its first factor is locally of finite type.
  have h := (StackInGroupoids.representableProperty_fst_prodMap_comp_fst_iff a a).2
    ((ha.smooth.baseChange a).of_le (Q := Spaces.LocallyOfFiniteTypeSpace) fun _ _ _ hf ↦
      (Spaces.SmoothSpace.locallyOfFinitePresentationSpace
        (Spaces.smoothSpace_def ▸ hf)).locallyOfFiniteTypeSpace)
  exact (ha.representableProperty_diagonal_iff hX.diagonal).2
    (.of_postcomp (.ofSheafMap (.yoneda_obj _) (.yoneda_obj _) _) h)

/-- For a section `x : T ⟶ Z` of a morphism `q : Z ⟶ T` to a scheme, the two projections of
`T ×_Z T` agree. -/
theorem twoFiberProduct_fst_eq_snd_of_section {Z : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {x : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Z}
    {q : Z ⟶ (StackInGroupoids.ofScheme T).toSchPseudofunctor} (e : x ≫ q ≅ 𝟙 _) :
    twoFiberProduct.fst.{u + 1, u} x x = twoFiberProduct.snd.{u + 1, u} x x :=
  -- Both are isomorphic to their composite with `x` and `q`.
  Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete ((ρ_ _).symm ≪≫ whiskerLeftIso _ e.symm ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (twoFiberProduct.iso.{u + 1, u} x x) q ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ e ≪≫ ρ_ _)

/-- **The projection of `T ×_X T` for a section.** Let `x : T ⟶ X` be a section of a morphism
`q : X ⟶ T` from a stack to a scheme. If the diagonal of `X` has the representable property `P`,
then so does the projection `T ×_X T ⟶ T`. -/
theorem RepresentableProperty.fst_of_diagonal_of_section {P : MorphismProperty SchemePresheaf.{u}}
    (h : RepresentableProperty P (StackInGroupoids.diagonal X)) {T : Scheme.{u}}
    {x : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {q : X.toSchPseudofunctor ⟶ (StackInGroupoids.ofScheme T).toSchPseudofunctor}
    (e : x ≫ q ≅ 𝟙 _) : RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} x x) := by
  let π := twoFiberProduct.fst.{u + 1, u} (StackInGroupoids.prodMap x x)
    (StackInGroupoids.diagonal X)
  let p₁ : (StackInGroupoids.ofScheme (T ⨯ T)).toSchPseudofunctor ⟶
      (StackInGroupoids.ofScheme T).toSchPseudofunctor :=
    StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map prod.fst)
  let δ : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶
      (StackInGroupoids.ofScheme (T ⨯ T)).toSchPseudofunctor :=
    StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map (prod.lift (𝟙 T) (𝟙 T)))
  have hδ (c : T ⨯ T ⟶ T) (hc : prod.lift (𝟙 T) (𝟙 T) ≫ c = 𝟙 T) :
      δ ≫ (StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map c) :
        (StackInGroupoids.ofScheme (T ⨯ T)).toSchPseudofunctor ⟶
          (StackInGroupoids.ofScheme T).toSchPseudofunctor) = 𝟙 _ :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      ((StackInGroupoids.ofSheafMapComp _ _).symm ≪≫
        eqToIso (congrArg _ ((Functor.map_comp _ _ _).symm.trans
          ((congrArg _ hc).trans (CategoryTheory.Functor.map_id _ T)))) ≪≫
        StackInGroupoids.ofSheafMapId _)
  -- The projections of `T ×_X T` agree, so `π : T ×_X T ⟶ T × T` is the first one followed by the
  -- diagonal `δ` of `T`.
  have hπ : (π ≫ p₁) ≫ δ = π :=
    StackInGroupoids.hom_ofScheme_prod_ext
      (Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
        whiskerLeftIso _ (eqToIso (hδ _ (prod.lift_fst _ _))) ≪≫ ρ_ _))
      (Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
        whiskerLeftIso _ (eqToIso (hδ _ (prod.lift_snd _ _))) ≪≫ ρ_ _ ≪≫
        (StackInGroupoids.ofProdMapDiagonalCompFst x x).symm ≪≫
        whiskerLeftIso _ (eqToIso (twoFiberProduct_fst_eq_snd_of_section e)) ≪≫
        StackInGroupoids.ofProdMapDiagonalCompSnd x x))
  -- As `δ` is fully faithful, the base change of `π` along `δ` is again `T ×_X T`.
  let s := twoFiberProduct.snd.{u + 1, u} δ π
  let κ := twoFiberProduct.lift.{u + 1, u} δ π (π ≫ p₁) (𝟙 _) (eqToIso hπ ≪≫ (λ_ _).symm)
  have hs (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (s.app S).toFunctor.IsEquivalence := by
    have : Mono (prod.lift (𝟙 T) (𝟙 T)) := mono_of_mono_fac (prod.lift_fst _ _)
    obtain ⟨_, _⟩ : (δ.app S).toFunctor.Full ∧ (δ.app S).toFunctor.Faithful :=
      (StackInGroupoids.Hom.isFiberwiseFullyFaithful_iff _).1
        ((StackInGroupoids.Hom.isFiberwiseFullyFaithful_ofSheafMap_iff
          (Scheme.fppfTopology.yoneda.map (prod.lift (𝟙 T) (𝟙 T)))).2 inferInstance) S.as.unop
    exact
      { full := twoFiberProduct.full_snd_app.{u + 1, u} δ π S
        faithful := twoFiberProduct.faithful_snd_app.{u + 1, u} δ π S
        -- `κ` is a section of `s` by definition.
        essSurj := ⟨fun y ↦ ⟨(κ.app S).toFunctor.obj y, ⟨Iso.refl _⟩⟩⟩ }
  refine (StackInGroupoids.representableProperty_fst_prodMap_comp_fst_iff x x).1
    ((representableProperty_iff_of_sourceEquiv s ?_).1
      ((representableProperty_fst_fst_iff δ (StackInGroupoids.prodMap x x)
        (StackInGroupoids.diagonal X)).2 (h.baseChange _)))
  exact (ρ_ _).symm ≪≫ whiskerLeftIso _ (eqToIso (hδ _ (prod.lift_fst _ _)).symm) ≪≫
    (α_ _ _ _).symm ≪≫ whiskerRightIso (twoFiberProduct.iso.{u + 1, u} δ π) p₁ ≪≫ α_ _ _ _

end TauCeti.AlgebraicGeometry
