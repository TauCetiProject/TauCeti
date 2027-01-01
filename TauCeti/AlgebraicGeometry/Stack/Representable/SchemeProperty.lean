/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SchemeLocal
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property

/-!
# Morphisms of stacks whose base changes to schemes are morphisms of schemes with a property

Let `Q` be a property of morphisms of schemes stable under base change, such as being an
immersion. A morphism of presheaves on schemes satisfies `Q.presheaf` if it is representable by
schemes and its base changes along morphisms from schemes satisfy `Q`. The morphisms `f : X ⟶ Y`
with `RepresentableProperty Q.presheaf` are those for which each base change `T ×_Y X ⟶ T` to a
scheme `T` is, up to equivalence, a morphism of schemes `U ⟶ T` with `Q`
(`representableProperty_presheaf_iff`). They are stable under composition when `Q` is, by the
general result `RepresentableProperty.comp` of `Stack/Representable/Property/Comp.lean`.

## Main results

* `TauCeti.AlgebraicGeometry.representableProperty_presheaf_iff`: a morphism has the property
  `Q.presheaf` exactly when each base change to a scheme `T` is equivalent over `T` to the stack
  of a scheme `U` with `U ⟶ T` satisfying `Q`.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.of_presheaf`: a morphism with the property
  `Q.presheaf` has every property of morphisms of algebraic spaces that holds for the morphisms of
  schemes with `Q`.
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

variable {Q : MorphismProperty Scheme.{u}} {X Y : SchPseudofunctor.{u}}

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

/-- Let `Q` be a property of morphisms of schemes stable under base change, and let `P` be a
property of morphisms of algebraic spaces that holds for every morphism of schemes with `Q`. A
morphism of stacks whose base changes to schemes are morphisms of schemes with `Q` has the
representable property `P`. For `P = Spaces.EtaleLocal Q` the hypothesis is
`Spaces.EtaleLocal.yoneda_map`. -/
theorem RepresentableProperty.of_presheaf [Q.IsStableUnderBaseChange]
    {P : MorphismProperty SchemePresheaf.{u}} [P.RespectsIso]
    (hQ : ∀ ⦃U T : Scheme.{u}⦄ (g : U ⟶ T), Q g → P (yoneda.map g)) {f : X ⟶ Y}
    (hf : RepresentableProperty Q.presheaf f) : RepresentableProperty P f := by
  refine (representableProperty_iff_forall_exists f).2 fun T y ↦ ?_
  obtain ⟨U, g, φ, hφ, hg, hQg⟩ := (representableProperty_presheaf_iff f).1 hf y
  exact ⟨_, φ, _, .yoneda_obj U, hφ, hg, hQ g hQg⟩

namespace StackInGroupoids

/-- Let `Q` be a property of morphisms of schemes stable under base change. A morphism `g` of fppf
sheaves is representable by schemes with base changes satisfying `Q` exactly when the morphism of
stacks in setoids it induces has the representable property `Q.presheaf`. -/
theorem representableProperty_presheaf_ofSheafMap_iff [Q.IsStableUnderBaseChange]
    {F G : Sheaf Scheme.fppfTopology.{u} (Type u)} (g : F ⟶ G) :
    RepresentableProperty Q.presheaf (ofSheafMap g) ↔ Q.presheaf g.hom := by
  rw [representableProperty_ofSheafMap_iff]
  exact ⟨fun h ↦ Spaces.presheaf_iff_forall_pullback_snd.2 fun _ t ↦ (h t).2, fun h _ t ↦
    ⟨(Spaces.IsAlgebraicSpace.yoneda_obj _).of_iso (h.rep.isPullback t).isoPullback,
      Spaces.presheaf_iff_forall_pullback_snd.1 h t⟩⟩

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
