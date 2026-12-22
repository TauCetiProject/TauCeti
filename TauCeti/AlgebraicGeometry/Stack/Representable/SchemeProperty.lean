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

private lemma isEquivalence_comp_app (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ S, (f.app S).toFunctor.IsEquivalence) (hg : ∀ S, (g.app S).toFunctor.IsEquivalence)
    (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : ((f ≫ g).app S).toFunctor.IsEquivalence := by
  have := hf S
  have := hg S
  rw [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
  infer_instance

/-- An isomorphism of fppf sheaves induces a morphism of stacks in setoids whose components are
equivalences. -/
lemma StackInGroupoids.isEquivalence_ofSheafMap_app
    {F G : Sheaf Scheme.fppfTopology.{u} (Type u)} (β : F ⟶ G) [IsIso β]
    (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : ((ofSheafMap β).app S).toFunctor.IsEquivalence := by
  have : IsIso β.hom := (sheafToPresheaf _ _).map_isIso β
  have hb : Function.Bijective (β.hom.app S.as) := (isIso_iff_bijective _).1 inferInstance
  rw [ofSheafMap_def]
  exact {
    faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
    full := (Pseudofunctor.full_ofPresheafMap_app_iff β.hom S).2 hb.1
    essSurj := ⟨fun y ↦ by
      let e {P : Scheme.{u}ᵒᵖ ⥤ Type u} := Pseudofunctor.ofPresheaf.objEquiv (P := P) S.as
      obtain ⟨x, hx⟩ := hb.2 (e y)
      exact ⟨e.symm x, ⟨eqToIso (e.injective hx)⟩⟩⟩ }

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
    have : IsIso ((sheafToPresheaf _ _).map β) := hiso
    isIso_of_reflects_iso β (sheafToPresheaf _ _)
  have hw : β ≫ α = Scheme.fppfTopology.yoneda.map (hP.rep.snd (𝟙 (yoneda.obj T))) :=
    Sheaf.hom_ext (hpb.w.trans (Category.comp_id _))
  refine ⟨_, hP.rep.snd (𝟙 (yoneda.obj T)), ofSheafMap β ≫ φ,
    isEquivalence_comp_app _ φ (isEquivalence_ofSheafMap_app β) hφ, ?_, hP.property_snd _⟩
  rw [← hw]
  exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
    (α_ _ _ _ ≪≫ whiskerLeftIso (ofSheafMap β) (eqToIso hα) ≪≫ (ofSheafMapComp β α).symm)

namespace RepresentableProperty

/-- A strong transformation whose components are equivalences has every representable property
`Q.presheaf` for `Q` stable under base change and containing the identities. -/
lemma of_isEquivalence_presheaf [Q.IsStableUnderBaseChange] [Q.ContainsIdentities] (f : X ⟶ Y)
    [∀ S, (f.app S).toFunctor.IsEquivalence] : RepresentableProperty Q.presheaf f := by
  refine (representableProperty_presheaf_iff f).2 fun T y ↦ ?_
  let e := (twoFiberProduct.fst.{u + 1, u} y f).equivalenceOfIsEquivalence
  refine ⟨T, 𝟙 T, e.inv, fun S ↦ ?_, ?_, Q.id_mem T⟩
  · rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app, Functor.toCatHom_toFunctor]
    infer_instance
  · refine Eq.trans ?_ (congrArg ofSheafMap (Scheme.fppfTopology.yoneda.map_id T)).symm
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (e.counit ≪≫ (ofSheafMapId _).symm)

/-- **Composites.** Let `Q` be a property of morphisms of schemes stable under base change and
composition. A composite of morphisms with the representable property `Q.presheaf` has it. For
`t : h_T ⟶ Z`, the base change `T ×_Z Y` is a scheme `U` over `T` with `Q`, and `T ×_Z X` is
`U ×_Y X`, a scheme over `U` with `Q`. -/
theorem comp_presheaf [Q.IsStableUnderBaseChange] [Q.IsStableUnderComposition]
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : RepresentableProperty Q.presheaf f)
    (hg : RepresentableProperty Q.presheaf g) : RepresentableProperty Q.presheaf (f ≫ g) := by
  rw [representableProperty_presheaf_iff] at hf hg ⊢
  intro T t
  obtain ⟨U, u, φ, hφ, hu, hQu⟩ := hg t
  -- `κ : U ⟶ Y ×_Z T` is an equivalence, and `U ×_Y X` is formed along its projection to `Y`.
  let κ := φ ≫ twoFiberProduct.swap.{u + 1, u} t g
  have hκ := isEquivalence_comp_app φ (twoFiberProduct.swap.{u + 1, u} t g) hφ inferInstance
  let w := κ ≫ twoFiberProduct.fst.{u + 1, u} g t
  obtain ⟨V, v, ψ, hψ, hv, hQv⟩ := hf w
  let μ := twoFiberProduct.mapRight.{u + 1, u} f κ (Iso.refl w)
  let π := twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g t f
  refine ⟨V, v ≫ u, ψ ≫ twoFiberProduct.swap.{u + 1, u} w f ≫ μ ≫ π ≫
    twoFiberProduct.swap.{u + 1, u} (f ≫ g) t, ?_, ?_, Q.comp_mem _ _ hQv hQu⟩
  · exact isEquivalence_comp_app _ _ hψ <| isEquivalence_comp_app _ _ inferInstance <|
      isEquivalence_comp_app _ _ (fun _ ↦ inferInstance) <|
        isEquivalence_comp_app _ _ inferInstance inferInstance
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
  have lift_isEquivalence {T : Scheme.{u}} {P : Sheaf Scheme.fppfTopology.{u} (Type u)}
      {p : P ⟶ Scheme.fppfTopology.yoneda.obj T} {q : P ⟶ F}
      {s : Scheme.fppfTopology.yoneda.obj T ⟶ G} (h : IsPullback p q s g)
      (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((twoFiberProduct.lift.{u + 1, u} _ _ _ _
        (ofSheafMapCompIsoOfEq h.w)).app S).toFunctor.IsEquivalence :=
    (isPullback_iff_isEquivalence_lift_ofSheafMap_app (ofSheafMapCompIsoOfEq h.w)).1 h S.as.unop
  constructor
  · intro h
    refine MorphismProperty.relative.of_exists fun T s ↦ ?_
    let s' : Scheme.fppfTopology.yoneda.obj T ⟶ G := ⟨s⟩
    -- The pullback sheaf `h_T ×_G F` presents the 2-fibre product.
    have hp := IsPullback.of_hasPullback s' g
    have hQ : Q.presheaf (pullback.fst s' g).hom :=
      ((representableProperty_iff _ _).1 h).2 (ofSheafMap s') (twoFiberProduct.lift.{u + 1, u}
        _ _ _ _ (ofSheafMapCompIsoOfEq hp.w)) _ (lift_isEquivalence hp)
          (Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
            (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _))
    have h₁ := hQ.rep.isPullback (𝟙 (yoneda.obj T))
    have h₂ : IsPullback (pullback.snd s' g).hom (pullback.fst s' g).hom g.hom s :=
      (hp.map (sheafToPresheaf Scheme.fppfTopology (Type u))).flip
    refine ⟨_, hQ.rep.fst (𝟙 (yoneda.obj T)) ≫ (pullback.snd s' g).hom,
      hQ.rep.snd (𝟙 (yoneda.obj T)), ?_, hQ.property_snd _⟩
    simpa using h₁.paste_horiz h₂
  · intro h
    refine (representableProperty_presheaf_iff _).2 fun T y ↦ ?_
    obtain ⟨s, rfl⟩ := exists_ofSheafMap_eq y
    have hp : IsPullback (Scheme.fppfTopology.yoneda.map (h.rep.snd s.hom))
        (⟨h.rep.fst s.hom⟩ : Scheme.fppfTopology.yoneda.obj (h.rep.pullback s.hom) ⟶ F) s g :=
      IsPullback.of_map (sheafToPresheaf Scheme.fppfTopology (Type u))
        (Sheaf.hom_ext (h.rep.isPullback s.hom).w.symm) (h.rep.isPullback s.hom).flip
    exact ⟨_, h.rep.snd s.hom, twoFiberProduct.lift.{u + 1, u} _ _ _ _
      (ofSheafMapCompIsoOfEq hp.w), lift_isEquivalence hp,
      Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
        (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _), h.property_snd _⟩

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
