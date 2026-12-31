/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Points.Topology

/-!
# Surjective morphisms of algebraic spaces

A morphism `f : F ⟶ G` of algebraic spaces is *surjective* if the map `|F| ⟶ |G|` on points,
`Spaces.pointSet.map f`, is surjective (Stacks, Definition 67.5.2 (03ME)). This file makes the
condition a `MorphismProperty` of presheaves on schemes, `Spaces.SurjectiveOnPoints`, and proves
its stability under composition and base change. For a morphism representable by schemes it says
that the base changes to schemes are surjective (`Spaces.pointSet.map_surjective_iff`).

For a morphism `f : F ⟶ h_T` from an algebraic space to a scheme and an étale atlas `h_U ⟶ F`, the
morphism `f` is surjective on points exactly when the morphism of schemes `U ⟶ T` is surjective
(`Spaces.SurjectiveOnPoints.iff_surjective_of_comp_eq`), so this condition on `U` does not depend on
the atlas. Surjectivity is a condition on the morphism to all of `T`, and not one on a single étale
chart `U ⟶ V` over `T`: every open immersion `U ⟶ T` has the surjective chart `𝟙 U`, so
`Spaces.EtaleLocal @Surjective` holds for it. For this reason it is defined here on points, while
smooth morphisms of algebraic spaces are the morphisms with `Spaces.EtaleLocal @Smooth`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.SurjectiveOnPoints`: morphisms of presheaves on schemes that
  are surjective on points.
* `TauCeti.AlgebraicGeometry.Spaces.SurjectiveOnPoints.yoneda_map_iff`: a morphism of schemes is
  surjective on points exactly when it is surjective.
* `TauCeti.AlgebraicGeometry.Spaces.SurjectiveOnPoints.iff_surjective_of_comp_eq`: surjectivity
  of a morphism to a scheme is read on an étale atlas of its source.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.surjectiveOnPoints`: étale atlases are surjective on
  points.

## References

* [Stacks Project, Definition 67.5.2](https://stacks.math.columbia.edu/tag/03ME)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

/-- A morphism `f : F ⟶ G` of presheaves on schemes is *surjective on points* if the map
`|F| ⟶ |G|` it induces on points is surjective (Stacks, Definition 67.5.2 (03ME)). -/
@[stacks 03ME]
def SurjectiveOnPoints : MorphismProperty SchemePresheaf.{u} := fun _ _ f ↦
  Function.Surjective (pointSet.map f)

namespace SurjectiveOnPoints

variable {F G : SchemePresheaf.{u}}

/-- Unfolds `SurjectiveOnPoints f` to the surjectivity of the map on points. -/
theorem iff_surjective_map {f : F ⟶ G} :
    SurjectiveOnPoints f ↔ Function.Surjective (pointSet.map f) :=
  Iff.rfl

/-- If a composite `f ≫ g` is surjective on points, so is `g`. -/
instance hasOfPrecompProperty : SurjectiveOnPoints.{u}.HasOfPrecompProperty ⊤ where
  of_precomp f g _ h := by
    rw [iff_surjective_map, pointSet.map_comp] at h
    exact h.of_comp

/-- Morphisms surjective on points contain the identities and are stable under composition. -/
instance isMultiplicative : SurjectiveOnPoints.{u}.IsMultiplicative where
  id_mem F := by
    rw [iff_surjective_map, pointSet.map_id]
    exact Function.surjective_id
  comp_mem f g hf hg := by
    rw [iff_surjective_map, pointSet.map_comp]
    exact (iff_surjective_map.1 hg).comp hf

/-- Morphisms surjective on points are stable under base change. -/
instance isStableUnderBaseChange : SurjectiveOnPoints.{u}.IsStableUnderBaseChange where
  of_isPullback {_ _ _ _ f _ _ _} sq hg := fun p ↦
    let ⟨_, hq⟩ := hg (pointSet.map f p)
    let ⟨r, _, hr⟩ := pointSet.exists_map_eq_map_eq sq hq
    ⟨r, hr⟩

/-- **Agreement with schemes.** A morphism of schemes is surjective on points, as a morphism of
presheaves, exactly when it is surjective. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    SurjectiveOnPoints (yoneda.map f) ↔ Surjective f :=
  (pointSet.map_surjective_iff (Functor.relativelyRepresentable.map yoneda f)).trans
    relative_map_iff

/-- Being surjective on points is invariant under isomorphism. -/
instance respectsIso : SurjectiveOnPoints.{u}.RespectsIso :=
  IsStableUnderBaseChange.respectsIso

/-- A morphism from a scheme is surjective on points exactly when the map `U → |F|` is
surjective, as it is for an étale atlas (`EtaleAtlas.ofHom_surjective`). -/
theorem iff_surjective_ofHom {U : Scheme.{u}} {a : yoneda.obj U ⟶ F} :
    SurjectiveOnPoints a ↔ Function.Surjective (pointSet.ofHom a) := by
  rw [iff_surjective_map, ← pointSet.map_comp_homeomorphOfScheme,
    (pointSet.homeomorphOfScheme U).surjective.of_comp_iff]

/-- If `f : F ⟶ G` is surjective on points and `|F|` is quasi-compact, then so is `|G|`. -/
theorem compactSpace {f : F ⟶ G} (hf : SurjectiveOnPoints f) [CompactSpace (pointSet F)] :
    CompactSpace (pointSet G) :=
  (iff_surjective_map.1 hf).compactSpace (pointSet.continuous_map f)

/-- Surjectivity on points is tested on base changes to schemes. -/
theorem iff_forall_pullback_snd {f : F ⟶ G} :
    SurjectiveOnPoints f ↔
      ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ G), SurjectiveOnPoints (pullback.snd f t) := by
  refine ⟨fun h _ t ↦ pullback_snd _ _ h, fun h p ↦ ?_⟩
  obtain ⟨T, t, x, rfl⟩ := pointSet.exists_ofHom_eq p
  obtain ⟨q, hq⟩ := h t (pointSet.ofHom (𝟙 _) x)
  exact ⟨pointSet.map (pullback.fst f t) q, by
    rw [pointSet.map_map, pullback.condition, ← pointSet.map_map, hq, pointSet.map_ofHom,
      Category.id_comp]⟩

/-- **Surjectivity is read on a cover.** Let `a : h_U ⟶ F` be surjective on points, for instance an
étale atlas (`EtaleAtlas.ofHom_surjective`). A morphism `f : F ⟶ h_T` to a scheme is surjective on
points exactly when the morphism of schemes `h : U ⟶ T` with `a ≫ f = h` is surjective. In
particular the surjectivity of `h` does not depend on the atlas. -/
theorem iff_surjective_of_comp_eq {U T : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : Function.Surjective (pointSet.ofHom a)) {f : F ⟶ yoneda.obj T} {h : U ⟶ T}
    (w : a ≫ f = yoneda.map h) : SurjectiveOnPoints f ↔ Surjective h := by
  have ha := iff_surjective_ofHom.2 ha
  rw [← yoneda_map_iff, ← w]
  exact ⟨comp_mem _ _ _ ha, of_precomp (W' := ⊤) _ _ _ trivial⟩

end SurjectiveOnPoints

/-- An étale atlas is surjective on points. -/
theorem EtaleAtlas.surjectiveOnPoints {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) : SurjectiveOnPoints a :=
  SurjectiveOnPoints.iff_surjective_map.2
    ((pointSet.map_surjective_iff ha.relativelyRepresentable).2 ha.surjective)

end TauCeti.AlgebraicGeometry.Spaces
