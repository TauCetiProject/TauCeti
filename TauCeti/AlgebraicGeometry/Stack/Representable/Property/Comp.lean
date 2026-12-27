/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SchemeLocal
public import TauCeti.AlgebraicGeometry.Stack.Representable.Comp

/-!
# Composites of morphisms with a property representable by algebraic spaces

Let `P` be a property of morphisms of algebraic spaces and `f` a morphism of pseudofunctors on
schemes. Having the representable property `P` (`TauCeti.AlgebraicGeometry.RepresentableProperty`)
does not change when `f` is replaced by an isomorphic morphism or composed with a fibrewise
equivalence of its target. If `P` is stable under composition and tested on schemes over the target
(`TauCeti.AlgebraicGeometry.Spaces.IsTestedOnSchemes`), then the morphisms with the representable
property `P` are stable under composition. This applies to smooth, étale and surjective morphisms.

## Main results

* `TauCeti.AlgebraicGeometry.representableProperty_iff_of_iso`,
  `TauCeti.AlgebraicGeometry.isRepresentableBySpaces_iff_of_iso`: invariance under isomorphism.
* `TauCeti.AlgebraicGeometry.representableProperty_comp_iff_of_isEquivalence`: invariance under
  fibrewise equivalences of the target.
* `TauCeti.AlgebraicGeometry.representableProperty_inf_iff`: the representable property `P ⊓ Q`.
* `TauCeti.AlgebraicGeometry.representableProperty_iff_forall_fst`: a representable property is
  tested on the base changes to schemes.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.baseChange_snd`,
  `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.baseChange_snd`: base change, as the second
  projection of a 2-fibre product.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.comp`: stability under composition.

## References

* [Stacks Project, Section 94.10](https://stacks.math.columbia.edu/tag/03YJ)
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

variable {P Q : MorphismProperty SchemePresheaf.{u}} {X Y Z : SchPseudofunctor.{u}}

/-- Representable properties are invariant under isomorphism of morphisms. -/
theorem representableProperty_iff_of_iso {f f' : X ⟶ Y} (e : f ≅ f') :
    RepresentableProperty P f ↔ RepresentableProperty P f' :=
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : ((𝟙 X : X ⟶ X).app S).toFunctor.IsEquivalence := by
    rw [Pseudofunctor.StrongTrans.categoryStruct_id_app, Cat.Hom.id_toFunctor]
    infer_instance
  representableProperty_iff_of_sourceEquiv (𝟙 X) (e ≪≫ (λ_ f').symm)

/-- Representability by algebraic spaces is invariant under isomorphism of morphisms. -/
theorem isRepresentableBySpaces_iff_of_iso {f f' : X ⟶ Y} (e : f ≅ f') :
    IsRepresentableBySpaces f ↔ IsRepresentableBySpaces f' :=
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : ((𝟙 X : X ⟶ X).app S).toFunctor.IsEquivalence := by
    rw [Pseudofunctor.StrongTrans.categoryStruct_id_app, Cat.Hom.id_toFunctor]
    infer_instance
  isRepresentableBySpaces_iff_of_sourceEquiv (𝟙 X) (e ≪≫ (λ_ f').symm)

/-- A morphism has the representable property `P ⊓ Q` exactly when it has both `P` and `Q`. -/
theorem representableProperty_inf_iff {f : X ⟶ Y} :
    RepresentableProperty (P ⊓ Q) f ↔ RepresentableProperty P f ∧ RepresentableProperty Q f := by
  refine ⟨fun h ↦ ⟨h.of_le inf_le_left, h.of_le inf_le_right⟩, fun ⟨hP, hQ⟩ ↦
    (representableProperty_iff _ _).2 ⟨hP.isRepresentableBySpaces, fun T y F φ α hφ hα ↦ ?_⟩⟩
  exact ⟨hP.prop y φ α hα, hQ.prop y φ α hα⟩

/-- If `f : X ⟶ Y` has the representable property `P` and the components of `ψ : Y ⟶ Y'` are
equivalences, then `f ≫ ψ` has the representable property `P`: it is equivalent to the base change
of `f` along an inverse of `ψ`. -/
theorem RepresentableProperty.comp_of_isEquivalence {Y' : SchPseudofunctor.{u}} {f : X ⟶ Y}
    (hf : RepresentableProperty P f) (ψ : Y ⟶ Y') [∀ S, (ψ.app S).toFunctor.IsEquivalence] :
    RepresentableProperty P (f ≫ ψ) := by
  let E := ψ.equivalenceOfIsEquivalence
  -- `κ : X ⟶ Y' ×_Y X` is a section of the second projection, which is an equivalence.
  let κ : X ⟶ twoFiberProduct.{u + 1, u} E.inv f :=
    twoFiberProduct.lift.{u + 1, u} E.inv f (f ≫ ψ) (𝟙 X)
      (α_ _ _ _ ≪≫ whiskerLeftIso f E.unit.symm ≪≫ ρ_ f ≪≫ (λ_ f).symm)
  let i : κ ≫ twoFiberProduct.snd.{u + 1, u} E.inv f ≅ 𝟙 X :=
    twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _
  have hκ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (κ.app S).toFunctor.IsEquivalence := by
    have hE := E.isEquivalence_inv_app S
    have hs := twoFiberProduct.isEquivalence_snd_app.{u + 1, u} E.inv f S
    let j : (κ.app S).toFunctor ⋙ ((twoFiberProduct.snd.{u + 1, u} E.inv f).app S).toFunctor ≅
        𝟭 _ := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp i S)
    have : ((κ.app S).toFunctor ⋙
        ((twoFiberProduct.snd.{u + 1, u} E.inv f).app S).toFunctor).IsEquivalence :=
      Functor.isEquivalence_of_iso j.symm
    exact Functor.isEquivalence_of_comp_right _
      ((twoFiberProduct.snd.{u + 1, u} E.inv f).app S).toFunctor
  exact (representableProperty_iff_of_sourceEquiv κ
    (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _).symm).2 (hf.baseChange E.inv)

/-- Representable properties are invariant under fibrewise equivalences of the target. -/
theorem representableProperty_comp_iff_of_isEquivalence {Y' : SchPseudofunctor.{u}} {f : X ⟶ Y}
    (ψ : Y ⟶ Y') [∀ S, (ψ.app S).toFunctor.IsEquivalence] :
    RepresentableProperty P (f ≫ ψ) ↔ RepresentableProperty P f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_of_isEquivalence ψ⟩
  let E := ψ.equivalenceOfIsEquivalence
  have hE := E.isEquivalence_inv_app
  exact (representableProperty_iff_of_iso
    (α_ _ _ _ ≪≫ whiskerLeftIso f E.unit.symm ≪≫ ρ_ f)).1 (h.comp_of_isEquivalence E.inv)

/-- **Representable properties are tested on schemes over the target.** For `P` respecting
isomorphisms, `f : X ⟶ Y` has the representable property `P` exactly when the projection
`T ×_Y X ⟶ T` has it for every scheme `T` over `Y`. -/
theorem representableProperty_iff_forall_fst [P.RespectsIso] {f : X ⟶ Y} :
    RepresentableProperty P f ↔
      ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y),
        RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} y f) := by
  refine ⟨fun h _ y ↦ h.baseChange y, fun h ↦ (representableProperty_iff _ _).2
    ⟨(isRepresentableBySpaces_iff _).2 fun T y ↦
      (h y).isRepresentableBySpaces.isRepresentableBySpace (isRepresentableBySpace_ofScheme T),
    fun T y F φ α hφ hα ↦ ?_⟩⟩
  -- The morphism of sheaves `α` has the representable property `P`, so its base change along the
  -- identity of `T` has `P`.
  have hP : RepresentableProperty P (StackInGroupoids.ofSheafMap α) :=
    hα ▸ (representableProperty_iff_of_sourceEquiv φ (Iso.refl _)).2 (h y)
  have := ((StackInGroupoids.representableProperty_ofSheafMap_iff α).1 hP (𝟙 _)).2
  rwa [← Category.comp_id (Limits.pullback.snd _ _), ← Limits.pullback.condition,
    P.cancel_left_of_respectsIso] at this

/-- The base change of a morphism with the representable property `P`, as the second projection of a
2-fibre product: if `f : X ⟶ Z` has `P`, so does `X ×_Z Y ⟶ Y`. -/
theorem RepresentableProperty.baseChange_snd {f : X ⟶ Z} (hf : RepresentableProperty P f)
    (g : Y ⟶ Z) : RepresentableProperty P (twoFiberProduct.snd.{u + 1, u} f g) :=
  (representableProperty_iff_of_sourceEquiv (twoFiberProduct.swap.{u + 1, u} f g)
    (twoFiberProduct.swapCompFst.{u + 1, u} f g).symm).2 (hf.baseChange g)

/-- The base change of a morphism representable by algebraic spaces, as the second projection of a
2-fibre product: if `f : X ⟶ Z` is representable by algebraic spaces, so is `X ×_Z Y ⟶ Y`. -/
theorem IsRepresentableBySpaces.baseChange_snd {f : X ⟶ Z} (hf : IsRepresentableBySpaces f)
    (g : Y ⟶ Z) : IsRepresentableBySpaces (twoFiberProduct.snd.{u + 1, u} f g) :=
  (isRepresentableBySpaces_iff_of_sourceEquiv (twoFiberProduct.swap.{u + 1, u} f g)
    (twoFiberProduct.swapCompFst.{u + 1, u} f g).symm).2 (hf.baseChange g)

section Comp

variable [P.RespectsIso] [Spaces.IsTestedOnSchemes P]

/-- Let `P` be tested on schemes over the target. The morphism of stacks induced by a morphism `g`
of algebraic spaces has the representable property `P` exactly when `g` has `P`. -/
theorem StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace
    {F G : Sheaf Scheme.fppfTopology.{u} (Type u)} (hF : Spaces.IsAlgebraicSpace F.obj)
    (hG : Spaces.IsAlgebraicSpace G.obj) (g : F ⟶ G) :
    RepresentableProperty P (ofSheafMap g) ↔ P g.hom := by
  rw [representableProperty_ofSheafMap_iff, Spaces.IsTestedOnSchemes.iff_forall_pullback_snd P _ hG]
  exact ⟨fun h _ t ↦ (h t).2, fun h T t ↦ ⟨Spaces.isAlgebraicSpace_pullback hF (.yoneda_obj T)
    hG.isSheaf hG.representableDiagonal _ _, h t⟩⟩

variable [P.IsStableUnderComposition]

/-- Stability of a representable property under composition, when the target is a scheme: then all
three pseudofunctors are representable by algebraic spaces. -/
private theorem RepresentableProperty.comp_of_ofScheme {T : Scheme.{u}} {a : X ⟶ Y}
    {b : Y ⟶ (StackInGroupoids.ofScheme T).toSchPseudofunctor} (ha : RepresentableProperty P a)
    (hb : RepresentableProperty P b) : RepresentableProperty P (a ≫ b) := by
  have hY := hb.isRepresentableBySpaces.isRepresentableBySpace (isRepresentableBySpace_ofScheme T)
  have hX := ha.isRepresentableBySpaces.isRepresentableBySpace hY
  obtain ⟨G, γ, hG, hγ⟩ := (isRepresentableBySpace_iff _).1 hY
  obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff _).1 hX
  let E := γ.equivalenceOfIsEquivalence
  have hE := E.isEquivalence_inv_app
  -- Presentations `F` of `X` and `G` of `Y`, in which `a` and `b` are morphisms of sheaves.
  obtain ⟨η, hη⟩ := StackInGroupoids.exists_ofSheafMap_eq (φ ≫ a ≫ E.inv)
  obtain ⟨ζ, hζ⟩ := StackInGroupoids.exists_ofSheafMap_eq
    (G := Scheme.fppfTopology.yoneda.obj T) (γ ≫ b)
  have hPη : P η.hom :=
    (StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF hG η).1
      (hη ▸ (representableProperty_iff_of_sourceEquiv φ (Iso.refl _)).2
        (ha.comp_of_isEquivalence E.inv))
  have hPζ : P ζ.hom :=
    (StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hG (.yoneda_obj T)
      ζ).1 (hζ ▸ (representableProperty_iff_of_sourceEquiv γ (Iso.refl _)).2 hb)
  refine (representableProperty_iff_of_sourceEquiv φ ?_).1
    ((StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF (.yoneda_obj T)
      (η ≫ ζ)).2 (P.comp_mem _ _ hPη hPζ))
  -- `rfl` identifies `vcomp` with the composition `≫` of strong transformations, and `E.hom`
  -- with `γ`.
  exact StackInGroupoids.ofSheafMapComp η ζ ≪≫ eqToIso (by rw [← hη, ← hζ]; rfl) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso φ (α_ _ _ _ ≪≫
      whiskerLeftIso a ((α_ _ _ _).symm ≪≫ whiskerRightIso E.counit b ≪≫ λ_ b))

/-- **Composites of morphisms with a representable property.** Let `P` be stable under composition
and tested on schemes over the target. If `f : X ⟶ Y` and `g : Y ⟶ Z` have the representable
property `P`, so does `f ≫ g`: for a scheme `T` over `Z`, the projection `T ×_Z X ⟶ T` is the
composite of the base change `X ×_Y (Y ×_Z T) ⟶ Y ×_Z T` of `f` and the base change
`Y ×_Z T ⟶ T` of `g`. -/
theorem RepresentableProperty.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : RepresentableProperty P f)
    (hg : RepresentableProperty P g) : RepresentableProperty P (f ≫ g) := by
  refine representableProperty_iff_forall_fst.2 fun T z ↦ ?_
  let p := twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g z f
  let s := twoFiberProduct.swap.{u + 1, u} (f ≫ g) z
  exact (representableProperty_iff_of_sourceEquiv (p ≫ s)
    ((twoFiberProduct.liftCompSnd.{u + 1, u} (f ≫ g) z _ _ _).symm ≪≫
      whiskerLeftIso p (twoFiberProduct.swapCompFst.{u + 1, u} (f ≫ g) z).symm ≪≫
        (α_ _ _ _).symm)).1
    ((hf.baseChange_snd (twoFiberProduct.fst.{u + 1, u} g z)).comp_of_ofScheme
      (hg.baseChange_snd z))

end Comp

end TauCeti.AlgebraicGeometry
