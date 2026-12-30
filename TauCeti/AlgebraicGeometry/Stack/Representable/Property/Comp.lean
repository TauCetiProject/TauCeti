/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SchemeLocal
public import TauCeti.AlgebraicGeometry.Stack.Representable.Comp
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Composites of morphisms with a property representable by algebraic spaces

Let `P` be a property of morphisms of algebraic spaces that respects isomorphisms, is stable under
composition and is tested on schemes over the target
(`TauCeti.AlgebraicGeometry.Spaces.IsTestedOnSchemes`). Then the morphisms of pseudofunctors on
schemes with the representable property `P` (`TauCeti.AlgebraicGeometry.RepresentableProperty`) are
stable under composition. This applies to smooth, étale and surjective morphisms.

For `f : X ⟶ Y`, `g : Y ⟶ Z` and a scheme `T` over `Z`, the projection `T ×_Z X ⟶ T` is the
composite of the base change `X ×_Y (Y ×_Z T) ⟶ Y ×_Z T` of `f` and the base change `Y ×_Z T ⟶ T`
of `g`. This reduces the statement to the case where `Z` is a scheme, and there to morphisms of
algebraic spaces.

## Main results

* `TauCeti.AlgebraicGeometry.representableProperty_iff_forall_fst`: a representable property is
  tested on the base changes to schemes.
* `StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace`:
  for a morphism of algebraic spaces, the representable property `P` is `P`.
* `StackInGroupoids.representableProperty_locallyOfFiniteTypeSpace_ofSheafMap_yoneda_map_iff`:
  a morphism of schemes is locally of finite type exactly when it is so as a morphism of stacks.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.comp`: stability under composition.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.of_comp_ofSheafMap`: cancellation over algebraic
  spaces.

## References

* [Stacks Project, Section 94.10](https://stacks.math.columbia.edu/tag/03YJ)
-/

public section

open CategoryTheory Bicategory MorphismProperty
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

variable {P : MorphismProperty SchemePresheaf.{u}} {X Y Z : SchPseudofunctor.{u}}

/-- **Representable properties are tested on schemes over the target.** A morphism `f : X ⟶ Y` has
the representable property `P` exactly when the projection `T ×_Y X ⟶ T` has it for every scheme
`T` over `Y`. -/
theorem representableProperty_iff_forall_fst {f : X ⟶ Y} :
    RepresentableProperty P f ↔
      ∀ ⦃T : Scheme.{u}⦄ (y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y),
        RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} y f) := by
  refine ⟨fun h _ y ↦ h.baseChange y, fun h ↦ (representableProperty_iff _ _).2
    ⟨(isRepresentableBySpaces_iff _).2 fun T y ↦
      (h y).isRepresentableBySpaces.isRepresentableBySpace (isRepresentableBySpace_ofScheme T),
    fun T y F φ α hφ hα ↦ ?_⟩⟩
  -- A presentation `φ` of `T ×_Y X` gives the presentation `s` of its base change along `𝟙 T`,
  -- with the same projection to `T`.
  let q := twoFiberProduct.fst.{u + 1, u} y f
  let s := twoFiberProduct.lift.{u + 1, u} (𝟙 _) q (φ ≫ q) φ (ρ_ _)
  have hs (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (s.app S).toFunctor.IsEquivalence :=
    Pseudofunctor.StrongTrans.isEquivalence_app_of_comp_iso s (twoFiberProduct.snd.{u + 1, u} _ q)
      (twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _) S
  -- Isomorphic morphisms to the stack of a scheme are equal, since its fibres are discrete.
  exact (h y).prop (𝟙 _) s α (hα ▸ Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
    (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _))

/-- If the morphism of stacks induced by a morphism `g` of fppf sheaves to a scheme has the
representable property `P`, then `g` has `P`. -/
theorem StackInGroupoids.prop_hom_of_representableProperty_ofSheafMap [P.RespectsIso]
    {F : Sheaf Scheme.fppfTopology.{u} (Type u)} {T : Scheme.{u}}
    {g : F ⟶ Scheme.fppfTopology.yoneda.obj T} (h : RepresentableProperty P (ofSheafMap g)) :
    P g.hom := by
  -- The base change of `g` along the identity of `T` is isomorphic to `g`.
  have h' := ((representableProperty_ofSheafMap_iff g).1 h (𝟙 (yoneda.obj T))).2
  have w := Limits.pullback.condition (f := g.hom) (g := 𝟙 (yoneda.obj T))
  rw [Category.comp_id] at w
  rwa [← w, P.cancel_left_of_respectsIso] at h'

section Comp

variable [P.RespectsIso] [Spaces.IsTestedOnSchemes P]

/-- Let `P` respect isomorphisms and be tested on schemes over the target. The morphism of stacks
induced by a morphism `g` of algebraic spaces has the representable property `P` exactly when `g`
has `P`. -/
theorem StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace
    {F G : Sheaf Scheme.fppfTopology.{u} (Type u)} (hF : Spaces.IsAlgebraicSpace F.obj)
    (hG : Spaces.IsAlgebraicSpace G.obj) (g : F ⟶ G) :
    RepresentableProperty P (ofSheafMap g) ↔ P g.hom := by
  rw [representableProperty_ofSheafMap_iff, Spaces.IsTestedOnSchemes.iff_forall_pullback_snd P _ hG]
  exact ⟨fun h _ t ↦ (h t).2, fun h T t ↦ ⟨Spaces.isAlgebraicSpace_pullback hF (.yoneda_obj T)
    hG.isSheaf hG.representableDiagonal _ _, h t⟩⟩

/-- A morphism of schemes is locally of finite type exactly when the morphism of stacks it induces
is. -/
@[simp]
theorem StackInGroupoids.representableProperty_locallyOfFiniteTypeSpace_ofSheafMap_yoneda_map_iff
    {U V : Scheme.{u}} (g : V ⟶ U) :
    RepresentableProperty Spaces.LocallyOfFiniteTypeSpace
      (ofSheafMap (Scheme.fppfTopology.yoneda.map g)) ↔ LocallyOfFiniteType g :=
  (representableProperty_ofSheafMap_iff_of_isAlgebraicSpace (.yoneda_obj V) (.yoneda_obj U) _).trans
    Spaces.LocallyOfFiniteTypeSpace.yoneda_map_iff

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

/-- **Composites of morphisms with a representable property.** Let `P` respect isomorphisms, be
stable under composition and be tested on schemes over the target. If `f : X ⟶ Y` and `g : Y ⟶ Z`
have the representable property `P`, so does `f ≫ g`. -/
theorem RepresentableProperty.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : RepresentableProperty P f)
    (hg : RepresentableProperty P g) : RepresentableProperty P (f ≫ g) := by
  refine representableProperty_iff_forall_fst.2 fun T z ↦ ?_
  -- `T ×_Z X ⟶ T` is `X ×_Y (Y ×_Z T) ⟶ Y ×_Z T ⟶ T`, a composite of base changes of `f` and `g`.
  let p := twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g z f
  let s := twoFiberProduct.swap.{u + 1, u} (f ≫ g) z
  exact (representableProperty_iff_of_sourceEquiv (p ≫ s)
    ((twoFiberProduct.pullbackRightPullbackFstCompSnd.{u + 1, u} g z f).symm ≪≫
      whiskerLeftIso p (twoFiberProduct.swapCompFst.{u + 1, u} (f ≫ g) z).symm ≪≫
        (α_ _ _ _).symm)).1
    ((hf.baseChange_snd (twoFiberProduct.fst.{u + 1, u} g z)).comp_of_ofScheme
      (hg.baseChange_snd z))

end Comp

/-- **Cancellation over algebraic spaces.** Let `P` respect isomorphisms, be tested on schemes over
the target and have the property that, for morphisms of algebraic spaces, `f` has `P` whenever
`f ≫ g` does; for instance `P` is being unramified. Let `f : X ⟶ G` be a morphism to an algebraic
space and `g : G ⟶ H` a morphism of algebraic spaces. If `f ≫ g` has the representable property `P`,
so does `f`. -/
theorem RepresentableProperty.of_comp_ofSheafMap [P.RespectsIso] [Spaces.IsTestedOnSchemes P]
    [(P.inverseImage Spaces.AlgSpace.toPresheaf.{u}).HasOfPostcompProperty ⊤]
    {G H : Sheaf Scheme.fppfTopology.{u} (Type u)} (hG : Spaces.IsAlgebraicSpace G.obj)
    (hH : Spaces.IsAlgebraicSpace H.obj) {f : X ⟶ (StackInGroupoids.ofSheaf G).toSchPseudofunctor}
    (g : G ⟶ H)
    (h : RepresentableProperty P (f ≫ StackInGroupoids.ofSheafMap g)) :
    RepresentableProperty P f := by
  have hH' : IsRepresentableBySpace (StackInGroupoids.ofSheaf H).toSchPseudofunctor := by
    rwa [StackInGroupoids.ofSheaf_toSchPseudofunctor, isRepresentableBySpace_ofPresheaf_iff]
  -- In a presentation `F` of `X`, the morphism `f` is a morphism `α` of sheaves.
  obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff _).1 
    (h.isRepresentableBySpaces.isRepresentableBySpace hH')
  obtain ⟨α, hα⟩ := StackInGroupoids.exists_ofSheafMap_eq (φ ≫ f)
  -- `rfl` identifies `vcomp` with the composition `≫` of strong transformations.
  have h' : RepresentableProperty P (StackInGroupoids.ofSheafMap (α ≫ g)) :=
    (representableProperty_iff_of_sourceEquiv φ (StackInGroupoids.ofSheafMapComp α g ≪≫
      eqToIso (by rw [← hα]; rfl) ≪≫ α_ φ f (StackInGroupoids.ofSheafMap g))).2 h
  rw [StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF hH] at h'
  refine (representableProperty_iff_of_sourceEquiv φ (eqToIso hα.symm)).1
    ((StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF hG α).2 ?_)
  let F' : Spaces.AlgSpace.{u} := ⟨F.obj, hF⟩
  let G' : Spaces.AlgSpace.{u} := ⟨G.obj, hG⟩
  let H' : Spaces.AlgSpace.{u} := ⟨H.obj, hH⟩
  exact of_postcomp (P.inverseImage Spaces.AlgSpace.toPresheaf) (W' := ⊤)
    (ObjectProperty.homMk α.hom : F' ⟶ G') (ObjectProperty.homMk g.hom : G' ⟶ H') trivial h'

end TauCeti.AlgebraicGeometry
