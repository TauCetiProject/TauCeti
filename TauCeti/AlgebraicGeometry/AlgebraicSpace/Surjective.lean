/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Surjective morphisms of algebraic spaces

A morphism `f : F ⟶ G` of presheaves on schemes is *surjective on points* if every field-valued
point `Spec K ⟶ G` lifts to a point `Spec L ⟶ F` over a field extension `L` of `K`. For algebraic
spaces this says that `f` is surjective on the underlying sets of points `|F| ⟶ |G|`, which is the
definition of a surjective morphism of algebraic spaces (Stacks, Definition 67.5.2 (03ME)).

For a morphism `f : F ⟶ h_T` from an algebraic space to a scheme and an étale atlas `h_U ⟶ F`, the
morphism `f` is surjective on points exactly when the morphism of schemes `U ⟶ T` is surjective
(`Spaces.SurjectiveOnPoints.iff_surjective_of_comp_eq`), so this condition on `U` does not depend on
the atlas. Surjectivity is a condition on the morphism to all of `T`, and not one on a single étale
chart `U ⟶ V` over `T`: every open immersion `U ⟶ T` has the surjective chart `𝟙 U`, so
`Spaces.EtaleLocal @Surjective` holds for it. For this reason it is defined here on points, while
smooth morphisms of algebraic spaces are the morphisms with `Spaces.EtaleLocal @Smooth`.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.SurjectiveOnPoints`: morphisms of presheaves on schemes along
  which field-valued points lift after a field extension.
* `TauCeti.AlgebraicGeometry.Spaces.SurjectiveOnPoints.yoneda_map_iff`: a morphism of schemes is
  surjective on points exactly when it is surjective.
* `TauCeti.AlgebraicGeometry.Spaces.SurjectiveOnPoints.iff_presheaf`: a morphism representable by
  schemes is surjective on points exactly when its base changes to schemes are surjective.
* `TauCeti.AlgebraicGeometry.Spaces.SurjectiveOnPoints.iff_surjective_of_comp_eq`: surjectivity
  of a morphism to a scheme is read on an étale atlas of its source.

## References

* [Stacks Project, Lemma 67.5.1](https://stacks.math.columbia.edu/tag/03MD)
* [Stacks Project, Definition 67.5.2](https://stacks.math.columbia.edu/tag/03ME)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

/-- A morphism `f : F ⟶ G` of presheaves on schemes is *surjective on points* if for every field
`K` and every point `y : Spec K ⟶ G` there are a field extension `K ⟶ L` and a point
`x : Spec L ⟶ F` over `Spec L ⟶ Spec K ⟶ G`. For algebraic spaces this is the surjectivity of
`|F| ⟶ |G|` (Stacks, Definition 67.5.2 (03ME)). -/
@[stacks 03ME]
def SurjectiveOnPoints : MorphismProperty SchemePresheaf.{u} := fun F G f ↦
  ∀ (K : Type u) [Field K] (y : yoneda.obj (Spec (.of K)) ⟶ G),
    ∃ (L : Type u) (_ : Field L) (i : K →+* L) (x : yoneda.obj (Spec (.of L)) ⟶ F),
      x ≫ f = yoneda.map (Spec.map (CommRingCat.ofHom i)) ≫ y

namespace SurjectiveOnPoints

variable {F G H : SchemePresheaf.{u}}

/-- Unfolds `SurjectiveOnPoints f` to the lifting of field-valued points after a field
extension. -/
theorem iff_forall_exists {f : F ⟶ G} :
    SurjectiveOnPoints f ↔
      ∀ (K : Type u) [Field K] (y : yoneda.obj (Spec (.of K)) ⟶ G),
        ∃ (L : Type u) (_ : Field L) (i : K →+* L) (x : yoneda.obj (Spec (.of L)) ⟶ F),
          x ≫ f = yoneda.map (Spec.map (CommRingCat.ofHom i)) ≫ y :=
  Iff.rfl

/-- If a composite `f ≫ g` is surjective on points, so is `g`. -/
instance hasOfPrecompProperty : SurjectiveOnPoints.{u}.HasOfPrecompProperty ⊤ where
  of_precomp f _ _ h K _ y :=
    let ⟨L, hL, i, x, hx⟩ := h K y
    ⟨L, hL, i, x ≫ f, by rw [Category.assoc, hx]⟩

/-- Morphisms surjective on points contain the identities and are stable under composition. -/
instance isMultiplicative : SurjectiveOnPoints.{u}.IsMultiplicative where
  id_mem F K _ y := ⟨K, ‹_›, .id K, y, by simp⟩
  comp_mem f g hf hg K _ z := by
    obtain ⟨L, _, i, y, hy⟩ := hg K z
    obtain ⟨M, _, j, x, hx⟩ := hf L y
    refine ⟨M, ‹_›, j.comp i, x, ?_⟩
    rw [reassoc_of% hx, hy, CommRingCat.ofHom_comp, Spec.map_comp, Functor.map_comp, Category.assoc]

/-- Morphisms surjective on points are stable under base change. -/
instance isStableUnderBaseChange : SurjectiveOnPoints.{u}.IsStableUnderBaseChange where
  of_isPullback {_ _ _ _ f _ _ _} sq hg := fun K _ y ↦
    let ⟨L, hL, i, x, hx⟩ := hg K (y ≫ f)
    ⟨L, hL, i, sq.lift x (yoneda.map (Spec.map (CommRingCat.ofHom i)) ≫ y)
      (hx.trans (Category.assoc _ _ _).symm), sq.lift_snd _ _ _⟩

/-- **Agreement with schemes.** A morphism of schemes is surjective on points, as a morphism of
presheaves, exactly when it is surjective. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    SurjectiveOnPoints (yoneda.map f) ↔ Surjective f := by
  refine ⟨fun h ↦ ⟨fun y ↦ ?_⟩, fun _ K _ y ↦ ?_⟩
  · obtain ⟨L, _, i, x, hx⟩ := h (Y.residueField y) (yoneda.map (Y.fromSpecResidueField y))
    obtain ⟨x, rfl⟩ := yoneda.map_surjective x
    rw [← Functor.map_comp, ← Functor.map_comp] at hx
    refine ⟨x default, ?_⟩
    rw [← Scheme.Hom.comp_apply, yoneda.map_injective hx, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  · obtain ⟨y, rfl⟩ := yoneda.map_surjective y
    obtain ⟨L, _, _, _, x, hx⟩ := f.exists_comp_eq_specMap_comp_of_surjective y
    exact ⟨L, ‹_›, algebraMap K L, yoneda.map x, by simp only [← Functor.map_comp, hx]⟩

/-- Surjectivity on points is tested on base changes to schemes. -/
theorem iff_forall_pullback_snd {f : F ⟶ G} :
    SurjectiveOnPoints f ↔
      ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ G), SurjectiveOnPoints (pullback.snd f t) := by
  refine ⟨fun h _ t ↦ pullback_snd _ _ h, fun h K _ y ↦ ?_⟩
  obtain ⟨L, _, i, x, hx⟩ := h y K (𝟙 _)
  exact ⟨L, ‹_›, i, x ≫ pullback.fst f y, by rw [Category.assoc, pullback.condition,
    reassoc_of% hx]⟩

/-- **Agreement on representable morphisms.** A morphism representable by schemes is surjective on
points exactly when its base changes to schemes are surjective morphisms of schemes (Stacks,
Lemma 67.5.1 (03MD)). -/
@[stacks 03MD]
theorem iff_presheaf {f : F ⟶ G} (hf : yoneda.relativelyRepresentable f) :
    SurjectiveOnPoints f ↔ MorphismProperty.presheaf @Surjective f := by
  refine ⟨fun h ↦ relative_of_snd hf fun T g ↦
    yoneda_map_iff.1 (of_isPullback (hf.isPullback g) h), fun h ↦ ?_⟩
  refine iff_forall_pullback_snd.2 fun T t ↦ ?_
  rw [← (hf.isPullback t).isoPullback_inv_snd, SurjectiveOnPoints.cancel_left_of_respectsIso]
  exact yoneda_map_iff.2 (h.property_snd t)

end SurjectiveOnPoints

/-- An étale atlas is surjective on points. -/
theorem EtaleAtlas.surjectiveOnPoints {F : SchemePresheaf.{u}} {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : EtaleAtlas a) : SurjectiveOnPoints a :=
  (SurjectiveOnPoints.iff_presheaf ha.relativelyRepresentable).2 ha.surjective

/-- **Surjectivity is read on a cover.** Let `a : h_U ⟶ F` be surjective on points, for instance an
étale atlas (`EtaleAtlas.surjectiveOnPoints`). A morphism `f : F ⟶ h_T` to a scheme is surjective on
points exactly when the morphism of schemes `h : U ⟶ T` with `a ≫ f = h` is surjective. In
particular the surjectivity of `h` does not depend on the atlas. -/
theorem SurjectiveOnPoints.iff_surjective_of_comp_eq {F : SchemePresheaf.{u}} {U T : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : SurjectiveOnPoints a) {f : F ⟶ yoneda.obj T} {h : U ⟶ T}
    (w : a ≫ f = yoneda.map h) : SurjectiveOnPoints f ↔ Surjective h := by
  rw [← yoneda_map_iff, ← w]
  exact ⟨comp_mem _ _ _ ha, of_precomp (W' := ⊤) _ _ _ trivial⟩

end TauCeti.AlgebraicGeometry.Spaces
