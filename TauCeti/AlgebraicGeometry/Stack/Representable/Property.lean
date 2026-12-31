/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Representable

/-!
# Properties of morphisms representable by algebraic spaces

Let `P` be a property of morphisms of presheaves on schemes, such as being a monomorphism or
`MorphismProperty.presheaf` of a property of morphisms of schemes. A morphism `f : X ⟶ Y` of
pseudofunctors on schemes which is representable by algebraic spaces *has `P`* if, for every
scheme `T` and every morphism `y : h_T ⟶ Y`, the base change `T ×_Y X ⟶ T`, which is a morphism
from an algebraic space to `T`, has `P` (Stacks, Section 94.10 (03YJ)).

The base change is an algebraic space only up to equivalence, so the condition is imposed on
every presentation of it: whenever `φ : F ⟶ T ×_Y X` is a morphism from the stack in setoids of
an fppf sheaf `F` whose components are equivalences, the composite `φ ≫ fst : F ⟶ h_T`, which is
induced by a unique morphism of sheaves `α : F ⟶ h_T` (`StackInGroupoids.exists_ofSheafMap_eq`),
satisfies `P α`. Since `f` is representable by algebraic spaces such presentations exist, so the
condition is not vacuous.

## Main declarations

* `TauCeti.AlgebraicGeometry.RepresentableProperty`: the morphisms representable by algebraic
  spaces all of whose base changes to schemes have `P`.
* `TauCeti.AlgebraicGeometry.representableProperty_inf_iff`: the representable property `P ⊓ Q`.
* `TauCeti.AlgebraicGeometry.representableProperty_iff_forall_exists`: for a property respecting
  isomorphisms, one presentation of each base change with the property suffices.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.prop_hom_of_representableProperty_ofSheafMap`: a
  morphism from an fppf sheaf to a scheme has `P` if the morphism of stacks it induces does.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.representableProperty_ofSheafMap_iff`: for a morphism
  of fppf sheaves, the property is read on its base changes to schemes in presheaves.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.baseChange`: the property is stable under base
  change.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.of_isEquivalence`: a morphism whose components
  are equivalences has the property, when `P` contains the isomorphisms;
  `RepresentableProperty.of_isEquivalence_of_respectsIso` is the variant for a property respecting
  isomorphisms and satisfied by the identities of schemes.
* `StackInGroupoids.Hom.IsFiberwiseEquiv.representableProperty`: the same for a fiberwise
  equivalence of stacks in groupoids.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.exists_isIso_comp_eq`: presentations by stacks in
  setoids of fppf sheaves are unique up to isomorphism of sheaves.

## References

* [Stacks Project, Section 94.10](https://stacks.math.columbia.edu/tag/03YJ)
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

namespace StackInGroupoids

/-- Presentations of a pseudofunctor `Z` on schemes by stacks in setoids of fppf sheaves are
unique up to isomorphism of sheaves, compatibly with a morphism `p` from `Z` to the stack in
setoids of a sheaf `G`: if `φ₁ : F₁ ⟶ Z` and `φ₂ : F₂ ⟶ Z` have equivalence components and
`φᵢ ≫ p` is induced by `αᵢ : Fᵢ ⟶ G`, then `α₂ = β ≫ α₁` for an isomorphism `β : F₂ ⟶ F₁`. -/
theorem exists_isIso_comp_eq {Z : SchPseudofunctor.{u}} {G : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (p : Z ⟶ (ofSheaf G).toSchPseudofunctor) {F₁ F₂ : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (φ₁ : (ofSheaf F₁).toSchPseudofunctor ⟶ Z) (φ₂ : (ofSheaf F₂).toSchPseudofunctor ⟶ Z)
    [∀ S, (φ₁.app S).toFunctor.IsEquivalence] [∀ S, (φ₂.app S).toFunctor.IsEquivalence]
    {α₁ : F₁ ⟶ G} {α₂ : F₂ ⟶ G} (h₁ : φ₁ ≫ p = ofSheafMap α₁) (h₂ : φ₂ ≫ p = ofSheafMap α₂) :
    ∃ β : F₂ ⟶ F₁, IsIso β ∧ β ≫ α₁ = α₂ := by
  -- `β` induces `φ₂` followed by an inverse of `φ₁`.
  let e := φ₁.equivalenceOfIsEquivalence
  obtain ⟨β, hβ⟩ := exists_ofSheafMap_eq (φ₂ ≫ e.inv)
  refine ⟨β, ?_, ofSheafMap_injective (Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete ?_)⟩
  · -- The components of the morphism of stacks induced by `β` are equivalences, so the
    -- components of `β` are bijections.
    have hβS (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        ((ofSheafMap β).app S).toFunctor.IsEquivalence := by
      rw [← hβ]
      infer_instance
    exact (isIso_iff_isEquivalence_ofSheafMap_app β).2 hβS
  · -- `β ≫ α₁` induces `(φ₂ ≫ e.inv) ≫ φ₁ ≫ p`, isomorphic to `φ₂ ≫ p` through the counit of `e`.
    -- (`rfl` identifies `vcomp` with the composition `≫` of strong transformations.)
    refine ofSheafMapComp β α₁ ≪≫ eqToIso (by rw [← hβ, ← h₁]; rfl) ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso φ₂ ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit p ≪≫ λ_ p) ≪≫ eqToIso h₂

end StackInGroupoids

/-- A morphism `f : X ⟶ Y` of pseudofunctors on schemes *has the property `P` of morphisms of
algebraic spaces* if it is representable by algebraic spaces and, for every scheme `T` and every
`y : h_T ⟶ Y`, the base change `T ×_Y X ⟶ T` has `P` (Stacks, Section 94.10 (03YJ)): for every
fppf sheaf `F` and every morphism `φ : F ⟶ T ×_Y X` whose components are equivalences, the
morphism of sheaves `α : F ⟶ h_T` inducing `φ ≫ fst` satisfies `P`. -/
def RepresentableProperty (P : MorphismProperty SchemePresheaf.{u})
    {X Y : SchPseudofunctor.{u}} (f : X ⟶ Y) : Prop :=
  IsRepresentableBySpaces f ∧
    ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y)
      ⦃F : Sheaf Scheme.fppfTopology.{u} (Type u)⦄
      (φ : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y f)
      (α : F ⟶ Scheme.fppfTopology.yoneda.obj T),
      (∀ S, (φ.app S).toFunctor.IsEquivalence) →
        φ ≫ twoFiberProduct.fst.{u + 1, u} y f = StackInGroupoids.ofSheafMap α → P α.hom

/-- Unfolding `RepresentableProperty`: the morphism is representable by algebraic spaces, and every
presentation `φ` of a base change `T ×_Y X` by an fppf sheaf `F` has `φ ≫ fst` induced by a
morphism of sheaves with `P`. -/
lemma representableProperty_iff (P : MorphismProperty SchemePresheaf.{u})
    {X Y : SchPseudofunctor.{u}} (f : X ⟶ Y) :
    RepresentableProperty P f ↔ IsRepresentableBySpaces f ∧
      ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y)
        ⦃F : Sheaf Scheme.fppfTopology.{u} (Type u)⦄
        (φ : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y f)
        (α : F ⟶ Scheme.fppfTopology.yoneda.obj T),
        (∀ S, (φ.app S).toFunctor.IsEquivalence) →
          φ ≫ twoFiberProduct.fst.{u + 1, u} y f = StackInGroupoids.ofSheafMap α → P α.hom :=
  Iff.rfl

namespace RepresentableProperty

variable {P Q : MorphismProperty SchemePresheaf.{u}} {X Y : SchPseudofunctor.{u}}
  {f : X ⟶ Y}

/-- A morphism with a representable property is representable by algebraic spaces. -/
lemma isRepresentableBySpaces (hf : RepresentableProperty P f) : IsRepresentableBySpaces f :=
  hf.1

/-- The base change `T ×_Y X ⟶ T` of a morphism with the representable property `P`, presented
by `φ : F ⟶ T ×_Y X` with equivalence components, is induced by a morphism of sheaves with `P`. -/
lemma prop {T : Scheme.{u}} (hf : RepresentableProperty P f)
    (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y)
    {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (φ : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y f)
    [∀ S, (φ.app S).toFunctor.IsEquivalence] (α : F ⟶ Scheme.fppfTopology.yoneda.obj T)
    (hα : φ ≫ twoFiberProduct.fst.{u + 1, u} y f = StackInGroupoids.ofSheafMap α) : P α.hom :=
  hf.2 y φ α inferInstance hα

/-- A representable property is monotone in the property of morphisms of algebraic spaces. -/
lemma of_le (hf : RepresentableProperty P f) (hPQ : P ≤ Q) : RepresentableProperty Q f :=
  ⟨hf.1, fun _ y _ φ α hφ hα ↦ hPQ _ (hf.2 y φ α hφ hα)⟩

/-- A representable property is stable under base change: if `f : X ⟶ Y` has `P`, so does the
projection `Y' ×_Y X ⟶ Y'` of its 2-fibre product with any `g : Y' ⟶ Y`. By the pasting law, a
presentation of `T ×_{Y'} (Y' ×_Y X)` is one of `T ×_Y X`, with the same projection to `T`. -/
lemma baseChange (hf : RepresentableProperty P f) {Y' : SchPseudofunctor.{u}} (g : Y' ⟶ Y) :
    RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} g f) := by
  refine ⟨hf.1.baseChange g, fun T y F φ α hφ hα ↦
    hf.2 (y ≫ g) (φ ≫ twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g f y) α
      (fun _ ↦ inferInstance) ?_⟩
  -- Both sides are morphisms into the stack of a scheme, whose fibres are discrete, so an
  -- invertible modification between them is an equality.
  rw [← hα]
  exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
    whiskerLeftIso φ (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _))

/-- A morphism whose components are equivalences has the representable property `P` for every
property `P` containing the isomorphisms. -/
lemma of_isEquivalence (hP : MorphismProperty.isomorphisms _ ≤ P) (f : X ⟶ Y)
    [∀ S, (f.app S).toFunctor.IsEquivalence] : RepresentableProperty P f := by
  refine ⟨IsRepresentableBySpaces.of_isEquivalence f, fun T y F φ α hφ hα ↦ hP _ ?_⟩
  -- `ofSheafMap α` is the composite of the equivalence `φ` and the base change of `f`.
  have : IsIso α := (StackInGroupoids.isIso_iff_isEquivalence_ofSheafMap_app α).2 fun S ↦ by
    rw [← hα]
    exact Pseudofunctor.StrongTrans.isEquivalence_comp_app φ (twoFiberProduct.fst.{u + 1, u} y f) S
  -- `(sheafToPresheaf _ _).map α` is `α.hom` by definition.
  exact (sheafToPresheaf _ _).map_isIso α

/-- A morphism whose components are equivalences has the representable property `P` for every
property `P` respecting isomorphisms and satisfied by the identities of schemes. -/
theorem of_isEquivalence_of_respectsIso [P.RespectsIso]
    (hP : ∀ T : Scheme.{u}, P (𝟙 (yoneda.obj T))) (f : X ⟶ Y)
    [∀ S, (f.app S).toFunctor.IsEquivalence] : RepresentableProperty P f := by
  have h := RepresentableProperty.of_isEquivalence le_rfl f
  refine (representableProperty_iff _ _).2 ⟨h.isRepresentableBySpaces, fun T y F φ α hφ hα ↦ ?_⟩
  have : IsIso α.hom := h.prop y φ α hα
  rw [← Category.comp_id α.hom, P.cancel_left_of_respectsIso]
  exact hP T

end RepresentableProperty

/-- A morphism has the representable property `P ⊓ Q` exactly when it has both `P` and `Q`. -/
theorem representableProperty_inf_iff {P Q : MorphismProperty SchemePresheaf.{u}}
    {X Y : SchPseudofunctor.{u}} {f : X ⟶ Y} :
    RepresentableProperty (P ⊓ Q) f ↔ RepresentableProperty P f ∧ RepresentableProperty Q f := by
  refine ⟨fun h ↦ ⟨h.of_le inf_le_left, h.of_le inf_le_right⟩, fun ⟨hP, hQ⟩ ↦
    (representableProperty_iff _ _).2 ⟨hP.isRepresentableBySpaces, fun T y F φ α hφ hα ↦ ?_⟩⟩
  exact ⟨hP.prop y φ α hα, hQ.prop y φ α hα⟩

/-- A fiberwise equivalence of stacks in groupoids has the representable property `P` for every
property `P` containing the isomorphisms. -/
lemma StackInGroupoids.Hom.IsFiberwiseEquiv.representableProperty
    {P : MorphismProperty SchemePresheaf.{u}} (hP : MorphismProperty.isomorphisms _ ≤ P)
    {X Y : StackInGroupoids.{u}} {f : Hom X Y} (hf : f.IsFiberwiseEquiv) :
    RepresentableProperty P f :=
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (f.app S).toFunctor.IsEquivalence :=
    (isFiberwiseEquiv_iff f).1 hf S.as.unop
  .of_isEquivalence hP f

/-- For a property `P` respecting isomorphisms, a morphism `f` has the representable property `P`
exactly when, for every scheme `T` and every `y : h_T ⟶ Y`, the base change `T ×_Y X` has one
presentation by an algebraic space `F` whose projection to `T` is induced by a morphism of sheaves
with `P`: presentations are unique up to isomorphism (`StackInGroupoids.exists_isIso_comp_eq`). -/
theorem representableProperty_iff_forall_exists {P : MorphismProperty SchemePresheaf.{u}}
    [P.RespectsIso] {X Y : SchPseudofunctor.{u}} (f : X ⟶ Y) :
    RepresentableProperty P f ↔
      ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y),
        ∃ (F : Sheaf Scheme.fppfTopology.{u} (Type u))
          (φ : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y f)
          (α : F ⟶ Scheme.fppfTopology.yoneda.obj T),
          Spaces.IsAlgebraicSpace F.obj ∧ (∀ S, (φ.app S).toFunctor.IsEquivalence) ∧
            φ ≫ twoFiberProduct.fst.{u + 1, u} y f = StackInGroupoids.ofSheafMap α ∧ P α.hom := by
  refine ⟨fun hf T y ↦ ?_,
    fun h ↦ ⟨(isRepresentableBySpaces_iff f).2 fun T y ↦ ?_, fun T y F φ α hφ hα ↦ ?_⟩⟩
  · obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff _).1
      ((isRepresentableBySpaces_iff f).1 hf.isRepresentableBySpaces y)
    obtain ⟨α, hα⟩ := StackInGroupoids.exists_ofSheafMap_eq (G := Scheme.fppfTopology.yoneda.obj T)
      (φ ≫ twoFiberProduct.fst.{u + 1, u} y f)
    exact ⟨F, φ, α, hF, hφ, hα, hf.2 y φ α hφ hα⟩
  · obtain ⟨F, φ, α, hF, hφ, -, -⟩ := h y
    exact (isRepresentableBySpace_iff _).2 ⟨F, φ, hF, hφ⟩
  · obtain ⟨F₁, φ₁, α₁, -, hφ₁, hα₁, hP⟩ := h y
    obtain ⟨β, hβ, rfl⟩ := StackInGroupoids.exists_isIso_comp_eq _ φ₁ φ hα₁ hα
    have : IsIso β.hom := (sheafToPresheaf _ _).map_isIso β
    exact (P.cancel_left_of_respectsIso β.hom α₁.hom).2 hP

namespace StackInGroupoids

open Limits

/-- If the morphism of stacks induced by a morphism `g` of fppf sheaves to a scheme has the
representable property `P`, then `g` has `P`. -/
theorem prop_hom_of_representableProperty_ofSheafMap
    {P : MorphismProperty SchemePresheaf.{u}} {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
    {T : Scheme.{u}} {g : F ⟶ Scheme.fppfTopology.yoneda.obj T}
    (h : RepresentableProperty P (ofSheafMap g)) : P g.hom := by
  -- The sheaf `F` presents the base change of `g` along `𝟙 T`, with projection `g` to `T`.
  let q : (ofSheaf F).toSchPseudofunctor ⟶ (ofScheme T).toSchPseudofunctor := ofSheafMap g
  let s := twoFiberProduct.lift.{u + 1, u} (𝟙 _) q q (𝟙 _) (ρ_ _ ≪≫ (λ_ _).symm)
  have hs (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (s.app S).toFunctor.IsEquivalence :=
    Pseudofunctor.StrongTrans.isEquivalence_app_of_comp_iso s (twoFiberProduct.snd.{u + 1, u} _ q)
      (twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _) S
  -- Isomorphic morphisms to the stack of a scheme are equal, since its fibres are discrete.
  exact ((representableProperty_iff _ _).1 h).2 (𝟙 _) s g hs
    (Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _))

/-- **Morphisms of sheaves.** For a property `P` respecting isomorphisms, the morphism of stacks
induced by a morphism `g : F ⟶ G` of fppf sheaves has the representable property `P` exactly when,
for every scheme `T` and every `t : h_T ⟶ G`, the presheaf `F ×_G h_T` is an algebraic space and its
projection to `h_T` has `P`. -/
theorem representableProperty_ofSheafMap_iff {P : MorphismProperty SchemePresheaf.{u}}
    [P.RespectsIso] {F G : Sheaf Scheme.fppfTopology.{u} (Type u)} (g : F ⟶ G) :
    RepresentableProperty P (ofSheafMap g) ↔
      ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ G.obj),
        Spaces.IsAlgebraicSpace (pullback g.hom t) ∧ P (pullback.snd g.hom t) := by
  -- The pullback sheaf `h_T ×_G F` presents the 2-fibre product, and its projection to `h_T` is
  -- `F ×_G h_T ⟶ h_T` in presheaves.
  have key {T : Scheme.{u}} (s : Scheme.fppfTopology.yoneda.obj T ⟶ G) :
      ∃ φ : (ofSheaf (pullback s g)).toSchPseudofunctor ⟶
          twoFiberProduct.{u + 1, u} (ofSheafMap s) (ofSheafMap g),
        (∀ S, (φ.app S).toFunctor.IsEquivalence) ∧
          φ ≫ twoFiberProduct.fst.{u + 1, u} _ _ = ofSheafMap (pullback.fst s g) := by
    have hp := IsPullback.of_hasPullback s g
    exact ⟨twoFiberProduct.lift.{u + 1, u} _ _ _ _ (ofSheafMapCompIsoOfEq hp.w),
      fun S ↦ (isPullback_iff_isEquivalence_lift_ofSheafMap_app _).1 hp S.as.unop,
      Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
        (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _)⟩
  have hsq {T : Scheme.{u}} (s : Scheme.fppfTopology.yoneda.obj T ⟶ G) :
      IsPullback (pullback.snd s g).hom (pullback.fst s g).hom g.hom s.hom :=
    ((IsPullback.of_hasPullback s g).map (sheafToPresheaf Scheme.fppfTopology (Type u))).flip
  refine ⟨fun h T t ↦ ?_, fun h ↦ (representableProperty_iff_forall_exists _).2 fun T y ↦ ?_⟩
  · let s : Scheme.fppfTopology.yoneda.obj T ⟶ G := ⟨t⟩
    obtain ⟨φ, hφ, hfst⟩ := key s
    refine ⟨?_, ?_⟩
    · refine Spaces.IsAlgebraicSpace.of_iso (hsq s).isoPullback
        ((isRepresentableBySpace_ofPresheaf_iff _).1 ?_)
      rw [← ofSheaf_toSchPseudofunctor]
      exact (isRepresentableBySpace_iff_of_isEquivalence φ).2
        ((isRepresentableBySpaces_iff _).1 h.isRepresentableBySpaces (ofSheafMap s))
    · rw [← (hsq s).isoPullback_inv_snd, P.cancel_left_of_respectsIso]
      exact ((representableProperty_iff _ _).1 h).2 _ φ _ hφ hfst
  · obtain ⟨s, rfl⟩ := exists_ofSheafMap_eq y
    obtain ⟨φ, hφ, hfst⟩ := key s
    obtain ⟨hA, hP⟩ := h s.hom
    refine ⟨_, φ, _, hA.of_iso (hsq s).isoPullback.symm, hφ, hfst, ?_⟩
    rw [← (hsq s).isoPullback_hom_snd, P.cancel_left_of_respectsIso]
    exact hP

end StackInGroupoids

end TauCeti.AlgebraicGeometry
