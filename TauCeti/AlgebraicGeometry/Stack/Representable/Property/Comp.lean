/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SchemeLocal
public import TauCeti.AlgebraicGeometry.Stack.Representable.Comp
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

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
  for a morphism of algebraic spaces, the representable property `P` is `P`;
  `StackInGroupoids.representableProperty_ofSheafMap_yoneda_map_iff` is the case of schemes.
* `StackInGroupoids.representableProperty_locallyOfFiniteTypeSpace_ofSheafMap_yoneda_map_iff`:
  a morphism of schemes is locally of finite type exactly when it is so as a morphism of stacks.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.exists_algSpace_representableProperty_iff`:
  for a composite of morphisms representable by algebraic spaces whose target is a scheme, the
  representable properties of the two morphisms and of the composite are those of a composite of
  morphisms of algebraic spaces.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.comp`: stability under composition.
* `TauCeti.AlgebraicGeometry.RepresentableProperty.prop_of_isEtaleSpace`: the property passes to
  étale charts of base changes to schemes.
* `TauCeti.AlgebraicGeometry.representableProperty_isEtaleSpace_of_isEquivalence`: a morphism whose
  components are equivalences is étale.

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
  exact StackInGroupoids.prop_hom_of_representableProperty_ofSheafMap
    ((representableProperty_iff_of_sourceEquiv φ (eqToIso hα.symm)).2 (h y))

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

/-- A morphism of schemes has a property of morphisms of algebraic spaces exactly when the morphism
of stacks it induces has the representable property. -/
theorem StackInGroupoids.representableProperty_ofSheafMap_yoneda_map_iff {W T : Scheme.{u}}
    (h : W ⟶ T) :
    RepresentableProperty P (X := (StackInGroupoids.ofScheme W).toSchPseudofunctor)
      (Y := (StackInGroupoids.ofScheme T).toSchPseudofunctor)
      (StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map h)) ↔ P (yoneda.map h) :=
  -- The presheaf map underlying `Scheme.fppfTopology.yoneda.map h` is `yoneda.map h` by definition.
  representableProperty_ofSheafMap_iff_of_isAlgebraicSpace (.yoneda_obj W) (.yoneda_obj T) _

/-- A morphism of schemes is locally of finite type exactly when the morphism of stacks it induces
is. -/
@[simp]
theorem StackInGroupoids.representableProperty_locallyOfFiniteTypeSpace_ofSheafMap_yoneda_map_iff
    {U V : Scheme.{u}} (g : V ⟶ U) :
    RepresentableProperty Spaces.LocallyOfFiniteTypeSpace
      (ofSheafMap (Scheme.fppfTopology.yoneda.map g)) ↔ LocallyOfFiniteType g :=
  (representableProperty_ofSheafMap_yoneda_map_iff g).trans
    Spaces.LocallyOfFiniteTypeSpace.yoneda_map_iff

/-- **Composites over a scheme are composites of algebraic spaces.** Let `a : X ⟶ Y` and
`b : Y ⟶ h_T` be representable by algebraic spaces, for a scheme `T`. Then there are algebraic
spaces `F` and `G` and morphisms `η : F ⟶ G` and `ζ : G ⟶ T` such that, for every property `P`
which respects isomorphisms and is tested on schemes over the target, `a`, `b` and `a ≫ b` have the
representable property `P` exactly when `η`, `ζ` and `η ≫ ζ` have `P`. -/
theorem IsRepresentableBySpaces.exists_algSpace_representableProperty_iff {T : Scheme.{u}}
    {a : X ⟶ Y} {b : Y ⟶ (StackInGroupoids.ofScheme T).toSchPseudofunctor}
    (ha : IsRepresentableBySpaces a) (hb : IsRepresentableBySpaces b) :
    ∃ (F G : Spaces.AlgSpace.{u}) (η : F ⟶ G) (ζ : G ⟶ Spaces.AlgSpace.ofScheme.obj T),
      ∀ (P : MorphismProperty SchemePresheaf.{u}) [P.RespectsIso] [Spaces.IsTestedOnSchemes P],
        (RepresentableProperty P a ↔ P.inverseImage Spaces.AlgSpace.toPresheaf η) ∧
        (RepresentableProperty P b ↔ P.inverseImage Spaces.AlgSpace.toPresheaf ζ) ∧
        (RepresentableProperty P (a ≫ b) ↔
          P.inverseImage Spaces.AlgSpace.toPresheaf (η ≫ ζ)) := by
  have hY := hb.isRepresentableBySpace (isRepresentableBySpace_ofScheme T)
  have hX := ha.isRepresentableBySpace hY
  obtain ⟨G, γ, hG, hγ⟩ := (isRepresentableBySpace_iff _).1 hY
  obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff _).1 hX
  let E := γ.equivalenceOfIsEquivalence
  have hE := E.isEquivalence_inv_app
  -- Presentations `F` of `X` and `G` of `Y`, in which `a` and `b` are morphisms of sheaves.
  obtain ⟨η, hη⟩ := StackInGroupoids.exists_ofSheafMap_eq (φ ≫ a ≫ E.inv)
  obtain ⟨ζ, hζ⟩ := StackInGroupoids.exists_ofSheafMap_eq
    (G := Scheme.fppfTopology.yoneda.obj T) (γ ≫ b)
  -- `P.inverseImage AlgSpace.toPresheaf` holds for a morphism of `AlgSpace` when `P` holds for the
  -- underlying morphism of presheaves, by definition.
  refine ⟨⟨F.obj, hF⟩, ⟨G.obj, hG⟩, ObjectProperty.homMk η.hom, ObjectProperty.homMk ζ.hom,
    fun P _ _ ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (representableProperty_comp_iff_of_isEquivalence E.inv).symm.trans <|
      (representableProperty_iff_of_sourceEquiv φ (eqToIso hη.symm)).symm.trans
        (StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF hG η)
  · exact (representableProperty_iff_of_sourceEquiv γ (eqToIso hζ.symm)).symm.trans
      (StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hG
        (.yoneda_obj T) ζ)
  · refine (representableProperty_iff_of_sourceEquiv φ ?_).symm.trans
      (StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace hF
        (.yoneda_obj T) (η ≫ ζ))
    -- `rfl` identifies `vcomp` with the composition `≫` of strong transformations. By definition,
    -- `E.hom` is `γ`.
    exact StackInGroupoids.ofSheafMapComp η ζ ≪≫ eqToIso (by rw [← hη, ← hζ]; rfl) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso φ (α_ _ _ _ ≪≫ whiskerLeftIso a (E.invCompCompIso b))

variable [P.IsStableUnderComposition]

/-- Stability of a representable property under composition, when the target is a scheme: then all
three pseudofunctors are representable by algebraic spaces. -/
private theorem RepresentableProperty.comp_of_ofScheme {T : Scheme.{u}} {a : X ⟶ Y}
    {b : Y ⟶ (StackInGroupoids.ofScheme T).toSchPseudofunctor} (ha : RepresentableProperty P a)
    (hb : RepresentableProperty P b) : RepresentableProperty P (a ≫ b) := by
  obtain ⟨_, _, η, ζ, h⟩ :=
    ha.isRepresentableBySpaces.exists_algSpace_representableProperty_iff hb.isRepresentableBySpaces
  obtain ⟨h₁, h₂, h₃⟩ := h P
  exact h₃.2 (MorphismProperty.comp_mem _ η ζ (h₁.1 ha) (h₂.1 hb))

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

/-- Let `f` have the representable property `P`, which étale morphisms have. For every étale
morphism `ψ : W ⟶ T ×_Y X` from a scheme, the composite `h : W ⟶ T` has `P`. -/
theorem RepresentableProperty.prop_of_isEtaleSpace {T W : Scheme.{u}} {f : X ⟶ Y}
    (hP : Spaces.IsEtaleSpace ≤ P) (hf : RepresentableProperty P f)
    {y : (StackInGroupoids.ofScheme T).toSchPseudofunctor ⟶ Y} {h : W ⟶ T}
    {ψ : (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶ twoFiberProduct.{u + 1, u} y f}
    (hψ : RepresentableProperty Spaces.IsEtaleSpace ψ)
    (e : ψ ≫ twoFiberProduct.fst.{u + 1, u} y f =
      StackInGroupoids.ofSheafMap (Scheme.fppfTopology.yoneda.map h)) : P (yoneda.map h) := by
  have h₁ : RepresentableProperty P (ψ ≫ twoFiberProduct.fst.{u + 1, u} y f) :=
    (hψ.of_le hP).comp (hf.baseChange y)
  rw [e] at h₁
  exact (StackInGroupoids.representableProperty_ofSheafMap_yoneda_map_iff h).1 h₁

end Comp

/-- A morphism whose components are equivalences has the representable property of being étale. -/
theorem representableProperty_isEtaleSpace_of_isEquivalence
    (f : X ⟶ Y) [∀ S, (f.app S).toFunctor.IsEquivalence] :
    RepresentableProperty Spaces.IsEtaleSpace f :=
  .of_isEquivalence_of_respectsIso (fun _ ↦ .id ⟨_, 𝟙 _, .of_isIso _⟩) f

end TauCeti.AlgebraicGeometry
