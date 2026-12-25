/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Representable.Property
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv

/-!
# Morphisms of stacks whose base changes to schemes are morphisms of schemes with a property

Let `Q` be a property of morphisms of schemes stable under base change, such as being an
immersion. A morphism of presheaves on schemes satisfies `Q.presheaf` if it is representable by
schemes and its base changes along morphisms from schemes satisfy `Q`. The morphisms `f : X ⟶ Y`
with `RepresentableProperty Q.presheaf` are those for which each base change `T ×_Y X ⟶ T` to a
scheme `T` is, up to equivalence, a morphism of schemes `U ⟶ T` with `Q`
(`representableProperty_presheaf_iff`). This description gives stability under composition, by
base changing twice.

## Main results

* `TauCeti.AlgebraicGeometry.representableProperty_presheaf_iff`: a morphism has the property
  `Q.presheaf` exactly when each base change to a scheme `T` is equivalent over `T` to the stack
  of a scheme `U` with `U ⟶ T` satisfying `Q`.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.comp_presheaf`: a composite of morphisms with
  the property `Q.presheaf` has it, when `Q` is stable under composition.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.representableProperty_presheaf_ofSheafMap_iff`: a
  morphism of fppf sheaves satisfies `Q.presheaf` exactly when the morphism of stacks it induces
  has the property `Q.presheaf`.

## References

* [Stacks Project, Section 94.10](https://stacks.math.columbia.edu/tag/03YJ)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack StackInGroupoids

universe u

variable {Q : MorphismProperty Scheme.{u}} {X Y Z : SchPseudofunctor.{u}}

/-- Let `Q` be a property of morphisms of schemes stable under base change. A morphism `f : X ⟶ Y`
has the representable property `Q.presheaf` exactly when, for every scheme `T` and every
`y : h_T ⟶ Y`, there are a morphism of schemes `g : U ⟶ T` with `Q` and an equivalence
`h_U ⟶ T ×_Y X` over `T`. -/
theorem representableProperty_presheaf_iff [Q.IsStableUnderBaseChange] (f : X ⟶ Y) :
    RepresentableProperty Q.presheaf f ↔
      ∀ ⦃T : Scheme.{u}⦄ (y : (ofScheme T).toSchPseudofunctor ⟶ Y),
        ∃ (U : Scheme.{u}) (g : U ⟶ T)
          (φ : (ofScheme U).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y f),
          (∀ S, (φ.app S).toFunctor.IsEquivalence) ∧
            φ ≫ twoFiberProduct.fst.{u + 1, u} y f =
              ofSheafMap (Scheme.fppfTopology.yoneda.map g) ∧ Q g := by
  rw [representableProperty_iff_forall_exists]
  refine forall₂_congr fun T y ↦ ⟨fun ⟨F, φ, α, _, hφ, hα, hP⟩ ↦ ?_,
    fun ⟨U, g, φ, hφ, hg, hQ⟩ ↦ ⟨_, φ, _, Spaces.IsAlgebraicSpace.yoneda_obj U, hφ, hg,
      MorphismProperty.relative_map (F := yoneda) hQ⟩⟩
  -- The scheme `U` representing the base change of `α` along the identity of `h_T` is
  -- isomorphic to `F`.
  have hpb := hP.rep.isPullback (𝟙 (yoneda.obj T))
  have hiso : IsIso (hP.rep.fst (𝟙 (yoneda.obj T))) := hpb.isIso_fst_of_isIso
  let β : Scheme.fppfTopology.yoneda.obj (hP.rep.pullback (𝟙 (yoneda.obj T))) ⟶ F :=
    ⟨hP.rep.fst (𝟙 (yoneda.obj T))⟩
  have hβ : IsIso β :=
    -- `(sheafToPresheaf _ _).map β` is `β.hom = hP.rep.fst _` by definition.
    have : IsIso ((sheafToPresheaf _ _).map β) := hiso
    isIso_of_reflects_iso β (sheafToPresheaf _ _)
  have hw : β ≫ α = Scheme.fppfTopology.yoneda.map (hP.rep.snd (𝟙 (yoneda.obj T))) :=
    Sheaf.hom_ext (hpb.w.trans (Category.comp_id _))
  refine ⟨_, hP.rep.snd (𝟙 (yoneda.obj T)), ofSheafMap β ≫ φ,
    fun S ↦ Pseudofunctor.StrongTrans.isEquivalence_comp_app (ofSheafMap β) φ S, ?_,
    hP.property_snd _⟩
  rw [← hw]
  exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
    (α_ _ _ _ ≪≫ whiskerLeftIso (ofSheafMap β) (eqToIso hα) ≪≫ (ofSheafMapComp β α).symm)

namespace RepresentableProperty

/-- **Composites.** Let `Q` be a property of morphisms of schemes stable under base change and
composition. A composite of morphisms with the representable property `Q.presheaf` has it. -/
theorem comp_presheaf [Q.IsStableUnderBaseChange] [Q.IsStableUnderComposition]
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : RepresentableProperty Q.presheaf f)
    (hg : RepresentableProperty Q.presheaf g) : RepresentableProperty Q.presheaf (f ≫ g) := by
  rw [representableProperty_presheaf_iff] at hf hg ⊢
  -- For `t : h_T ⟶ Z`, the base change `T ×_Z Y` is a scheme `U` over `T` with `Q`, and `T ×_Z X`
  -- is `U ×_Y X`, a scheme over `U` with `Q`.
  intro T t
  obtain ⟨U, u, φ, hφ, hu, hQu⟩ := hg t
  -- `κ : U ⟶ Y ×_Z T` is an equivalence, and `U ×_Y X` is formed along its projection to `Y`.
  let κ := φ ≫ twoFiberProduct.swap.{u + 1, u} t g
  have hκ (S) : (κ.app S).toFunctor.IsEquivalence :=
    Pseudofunctor.StrongTrans.isEquivalence_comp_app φ _ S
  let w := κ ≫ twoFiberProduct.fst.{u + 1, u} g t
  obtain ⟨V, v, ψ, hψ, hv, hQv⟩ := hf w
  let μ := twoFiberProduct.mapRight.{u + 1, u} f κ (Iso.refl w)
  let π := twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g t f
  refine ⟨V, v ≫ u, ψ ≫ twoFiberProduct.swap.{u + 1, u} w f ≫ μ ≫ π ≫
    twoFiberProduct.swap.{u + 1, u} (f ≫ g) t, ?_, ?_, Q.comp_mem _ _ hQv hQu⟩
  · exact fun _ ↦ inferInstance
  · -- The projection of `U ×_Y X ≃ T ×_Z X` to `T` is the projection to `U` followed by `u`.
    have e₁ : κ ≫ twoFiberProduct.snd.{u + 1, u} g t ≅
        ofSheafMap (Scheme.fppfTopology.yoneda.map u) :=
      α_ _ _ _ ≪≫ whiskerLeftIso φ (twoFiberProduct.swapCompSnd t g) ≪≫ eqToIso hu
    have e₂ : (μ ≫ π) ≫ twoFiberProduct.snd.{u + 1, u} (f ≫ g) t ≅
        twoFiberProduct.snd.{u + 1, u} f w ≫ κ ≫ twoFiberProduct.snd.{u + 1, u} g t :=
      α_ _ _ _ ≪≫ whiskerLeftIso μ (twoFiberProduct.liftCompSnd _ _ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (twoFiberProduct.mapRightCompSnd f κ (Iso.refl w)) _ ≪≫ α_ _ _ _
    rw [Functor.map_comp]
    refine Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (?_ ≪≫ (ofSheafMapComp _ _).symm)
    exact α_ _ _ _ ≪≫ whiskerLeftIso ψ (α_ _ _ _ ≪≫
      whiskerLeftIso (twoFiberProduct.swap.{u + 1, u} w f)
        ((whiskerRightIso (α_ _ _ _).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso (μ ≫ π) (twoFiberProduct.swapCompFst (f ≫ g) t)) ≪≫ e₂) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (twoFiberProduct.swapCompSnd w f) _ ≪≫
        whiskerLeftIso _ e₁) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (eqToIso hv) _

end RepresentableProperty

namespace StackInGroupoids

/-- Let `Q` be a property of morphisms of schemes stable under base change. A morphism `g` of fppf
sheaves is representable by schemes with base changes satisfying `Q` exactly when the morphism of
stacks in setoids it induces has the representable property `Q.presheaf`. -/
theorem representableProperty_presheaf_ofSheafMap_iff [Q.IsStableUnderBaseChange]
    {F G : Sheaf Scheme.fppfTopology.{u} (Type u)} (g : F ⟶ G) :
    RepresentableProperty Q.presheaf (ofSheafMap g) ↔ Q.presheaf g.hom := by
  rw [representableProperty_ofSheafMap_iff]
  refine ⟨fun h ↦ MorphismProperty.relative.of_exists fun T t ↦ ?_, fun h T t ↦ ⟨?_, ?_⟩⟩
  · have hQ := (h t).2
    exact ⟨_, hQ.rep.fst (𝟙 (yoneda.obj T)) ≫ pullback.fst g.hom t, hQ.rep.snd (𝟙 (yoneda.obj T)),
      by simpa using (hQ.rep.isPullback (𝟙 (yoneda.obj T))).paste_horiz (.of_hasPullback g.hom t),
      hQ.property_snd _⟩
  · exact (Spaces.IsAlgebraicSpace.yoneda_obj _).of_iso (h.rep.isPullback t).isoPullback
  · exact (MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback g.hom t) h

/-- Let `Q` be a property of morphisms of schemes stable under base change. A morphism of schemes
satisfies `Q` exactly when the morphism of represented stacks it induces has the representable
property `Q.presheaf`. -/
theorem representableProperty_presheaf_ofSheafMap_yoneda_map_iff [Q.IsStableUnderBaseChange]
    {T S : Scheme.{u}} (t : T ⟶ S) :
    RepresentableProperty Q.presheaf (ofSheafMap (Scheme.fppfTopology.yoneda.map t)) ↔ Q t :=
  (representableProperty_presheaf_ofSheafMap_iff _).trans
    (MorphismProperty.relative_map_iff (F := yoneda))

end StackInGroupoids

end TauCeti.AlgebraicGeometry
