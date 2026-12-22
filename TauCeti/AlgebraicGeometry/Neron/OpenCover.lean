/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cover.Open
public import TauCeti.AlgebraicGeometry.Neron.BaseChange

/-!
# The Néron mapping property is local on the base

Let `j : η ⟶ S` be a morphism of schemes and `𝒰` an open cover of `S`, and let
`j' i : η' i ⟶ 𝒰.X i` be the base change of `j` to the `i`-th member of `𝒰`. If, for every `i`,
the restriction `X ×_S 𝒰.X i` of an `S`-scheme `X` has the mapping property relative to `j' i`,
then `X` has the mapping property relative to `j`. This holds for every class `P` of test
morphisms which is stable under base change and under precomposition with open immersions, in
particular for smooth test morphisms. Since smooth base change restricts the Néron mapping
property to open subschemes of the base, the Néron mapping property of `X` is equivalent to that
of all its restrictions to the members of an open cover.

This is how the Néron mapping property of a model glued from local pieces is verified: over a
Dedekind scheme, Néron models over the local rings at the finitely many closed points of bad
reduction and an abelian scheme over a dense open subscheme are spread out to an open cover of
the base and glued, and the glued scheme has the mapping property because each of its
restrictions does.

## Main results

* `TauCeti.AlgebraicGeometry.Neron.MappingProperty.of_openCover`: the mapping property for a
  class of test morphisms stable under base change and under precomposition with open immersions
  holds as soon as it holds on the members of an open cover of the base.
* `TauCeti.AlgebraicGeometry.Neron.mappingProperty_iff_of_openCover`: for such a class which is
  moreover stable under postcomposition with open immersions, the mapping property holds exactly
  when it holds on every member of an open cover of the base.
* `TauCeti.AlgebraicGeometry.Neron.neronMappingProperty_iff_of_openCover`: the Néron mapping
  property holds exactly when it holds on every member of an open cover of the base.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.2, Definition 1, and §1.4, Proposition 1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Neron

universe v u

variable {η S : Scheme.{u}} {j : η ⟶ S} {𝒰 : S.OpenCover.{v}} {η' : 𝒰.I₀ → Scheme.{u}}
  {j' : ∀ i, η' i ⟶ 𝒰.X i} {g' : ∀ i, η' i ⟶ η}

namespace MappingProperty

variable {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
  [P.RespectsLeft @IsOpenImmersion]

/-- Let `Y` be an `S`-scheme with structure morphism in `P`, and suppose that restriction along
`j` is injective on `S`-morphisms into `X` from every `P`-scheme over the member `𝒰.X i` of an
open cover of `S`. Then extensions to `Y ×_S 𝒰.X i` and to `Y ×_S 𝒰.X k` of the restrictions of
one morphism `φ : Y ×_S η ⟶ X ×_S η` agree on the overlap of the two restrictions of `Y`. -/
private theorem pullback_fst_comp_left_eq_pullback_snd_comp_left {X Y : Over S} (hY : P Y.hom)
    {i k : 𝒰.I₀} (hinj : ∀ Z : Over (𝒰.X i), P Z.hom →
      Function.Injective ((Over.pullback j).map : ((Over.map (𝒰.f i)).obj Z ⟶ X) → _))
    {φ : (Over.pullback j).obj Y ⟶ (Over.pullback j).obj X}
    {ψi : (Over.map (𝒰.f i)).obj ((Over.pullback (𝒰.f i)).obj Y) ⟶ X}
    {ψk : (Over.map (𝒰.f k)).obj ((Over.pullback (𝒰.f k)).obj Y) ⟶ X}
    (hψi : (Over.pullback j).map ψi =
      (Over.pullback j).map ((Over.mapPullbackAdj (𝒰.f i)).counit.app Y) ≫ φ)
    (hψk : (Over.pullback j).map ψk =
      (Over.pullback j).map ((Over.mapPullbackAdj (𝒰.f k)).counit.app Y) ≫ φ) :
    pullback.fst (pullback.fst Y.hom (𝒰.f i)) (pullback.fst Y.hom (𝒰.f k)) ≫ ψi.left =
      pullback.snd (pullback.fst Y.hom (𝒰.f i)) (pullback.fst Y.hom (𝒰.f k)) ≫ ψk.left := by
  -- The overlap, as a `P`-scheme over `𝒰.X i`, with its two maps to the restrictions of `Y`.
  let W : Over (𝒰.X i) :=
    Over.mk (pullback.fst (pullback.fst Y.hom (𝒰.f i)) (pullback.fst Y.hom (𝒰.f k)) ≫
      ((Over.pullback (𝒰.f i)).obj Y).hom)
  have hW : P W.hom := MorphismProperty.RespectsLeft.precomp (Q := @IsOpenImmersion) _
    inferInstance _ (P.pullback_snd _ _ hY)
  let α : (Over.map (𝒰.f i)).obj W ⟶ (Over.map (𝒰.f i)).obj ((Over.pullback (𝒰.f i)).obj Y) :=
    Over.homMk (pullback.fst _ _)
  let β : (Over.map (𝒰.f i)).obj W ⟶ (Over.map (𝒰.f k)).obj ((Over.pullback (𝒰.f k)).obj Y) :=
    Over.homMk (pullback.snd (pullback.fst Y.hom (𝒰.f i)) (pullback.fst Y.hom (𝒰.f k))) (by
      dsimp [W]
      rw [Category.assoc, ← pullback.condition, ← pullback.condition]
      exact (pullback.condition_assoc (f := pullback.fst Y.hom (𝒰.f i))
        (g := pullback.fst Y.hom (𝒰.f k)) Y.hom).symm)
  have hαβ : α ≫ (Over.mapPullbackAdj (𝒰.f i)).counit.app Y =
      β ≫ (Over.mapPullbackAdj (𝒰.f k)).counit.app Y := by
    ext1
    simpa [α, β] using pullback.condition
  -- Both composites extend the same morphism from the base change of the overlap.
  have : α ≫ ψi = β ≫ ψk := by
    refine hinj W hW ?_
    simp only [Functor.map_comp, hψi, hψk, ← Functor.map_comp_assoc, hαβ]
  exact congr($(this).left)

/-- The mapping property for a class `P` of test morphisms which is stable under base change and
under precomposition with open immersions holds for `X` as soon as it holds for the restrictions
`X ×_S 𝒰.X i` of `X` to the members of an open cover `𝒰` of `S`, relative to the base changes
`j' i` of `j` (Bosch–Lütkebohmert–Raynaud, *Néron Models*, §1.4, Proposition 1). The local
extensions are assembled with Mathlib's `Scheme.Cover.glueMorphisms`. -/
theorem of_openCover (sq : ∀ i, IsPullback (j' i) (g' i) (𝒰.f i) j) {X : Over S}
    (h : ∀ i, MappingProperty P (j' i) ((Over.pullback (𝒰.f i)).obj X)) :
    MappingProperty P j X where
  bijective Y hY := by
    -- Restriction along `j` is bijective for every test object over a member of the cover.
    have hloc (i : 𝒰.I₀) (Z : Over (𝒰.X i)) (hZ : P Z.hom) :=
      ((sq i).bijective_over_pullback_map_iff X Z).1 ((h i).bijective Z hZ)
    have hY' (i : 𝒰.I₀) : P ((Over.pullback (𝒰.f i)).obj Y).hom := P.pullback_snd _ _ hY
    refine ⟨fun f₁ f₂ hf ↦ 𝒰.hom_ext_of_counit fun i ↦ (hloc i _ (hY' i)).1 ?_, fun φ ↦ ?_⟩
    · simp only [Functor.map_comp, hf]
    -- Extend `φ` on each restriction of `Y`, and glue the extensions.
    choose ψ hψ using fun i ↦ (hloc i _ (hY' i)).2
      ((Over.pullback j).map ((Over.mapPullbackAdj (𝒰.f i)).counit.app Y) ≫ φ)
    -- The restrictions of `Y` form the open cover `𝒰.pullback₁ Y.hom` of `Y.left`: by the
    -- definition of `Scheme.Cover.pullback₁`, its `i`-th member is
    -- `((Over.pullback (𝒰.f i)).obj Y).left`, the source of `(ψ i).left`, and its `i`-th inclusion
    -- is the underlying morphism of the counit at `Y`
    -- (`Scheme.OpenCover.pullback₁_f_eq_counit_app_left`). So the `(ψ i).left` form a family on
    -- this cover, and `compat` is its compatibility on the overlaps.
    have compat (i k : 𝒰.I₀) := pullback_fst_comp_left_eq_pullback_snd_comp_left hY
      (fun Z hZ ↦ (hloc i Z hZ).1) (hψ i) (hψ k)
    -- The extensions glue, by Mathlib's `Scheme.Cover.glueMorphisms`.
    let G : Y ⟶ X := Over.homMk
      (Scheme.Cover.glueMorphisms (𝒰.pullback₁ Y.hom) (fun i ↦ (ψ i).left) compat)
      (Scheme.Cover.hom_ext (𝒰.pullback₁ Y.hom) _ _ fun (i : 𝒰.I₀) ↦ by
        rw [← Category.assoc, Scheme.Cover.ι_glueMorphisms (𝒰.pullback₁ Y.hom) _ compat i,
          𝒰.pullback₁_f_eq_counit_app_left]
        exact (Over.w (ψ i)).trans (Over.w ((Over.mapPullbackAdj (𝒰.f i)).counit.app Y)).symm)
    have hG (i : 𝒰.I₀) : (Over.mapPullbackAdj (𝒰.f i)).counit.app Y ≫ G = ψ i := by
      ext1
      rw [Over.comp_left, ← 𝒰.pullback₁_f_eq_counit_app_left]
      exact Scheme.Cover.ι_glueMorphisms (𝒰.pullback₁ Y.hom) _ compat i
    exact ⟨G, 𝒰.pullback_hom_ext_of_counit j fun i ↦ by rw [← Functor.map_comp, hG, hψ i]⟩

end MappingProperty

/-- The mapping property for a class `P` of test morphisms which is stable under base change and
under pre- and postcomposition with open immersions is local on the base: an `S`-scheme `X` has the
property relative to `j` exactly when, for every member `𝒰.X i` of an open cover of `S`, its
restriction `X ×_S 𝒰.X i` has the property relative to the base change `j' i` of `j`. -/
theorem mappingProperty_iff_of_openCover {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.RespectsLeft @IsOpenImmersion]
    [P.RespectsRight @IsOpenImmersion] (sq : ∀ i, IsPullback (j' i) (g' i) (𝒰.f i) j)
    {X : Over S} :
    MappingProperty P j X ↔ ∀ i, MappingProperty P (j' i) ((Over.pullback (𝒰.f i)).obj X) :=
  ⟨fun h i ↦ h.pullback (fun _ hY ↦ MorphismProperty.RespectsRight.postcomp (Q := @IsOpenImmersion)
    (𝒰.f i) inferInstance _ hY) (sq i), MappingProperty.of_openCover sq⟩

/-- The Néron mapping property is local on the base: an `S`-scheme `X` has the Néron mapping
property relative to `j` exactly when, for every member `𝒰.X i` of an open cover of `S`, its
restriction `X ×_S 𝒰.X i` has the Néron mapping property relative to the base change `j' i` of
`j`. -/
theorem neronMappingProperty_iff_of_openCover (sq : ∀ i, IsPullback (j' i) (g' i) (𝒰.f i) j)
    {X : Over S} :
    NeronMappingProperty j X ↔
      ∀ i, NeronMappingProperty (j' i) ((Over.pullback (𝒰.f i)).obj X) := by
  -- Instance search does not find `RespectsLeft` and `RespectsRight` from Mathlib's `Respects`
  -- instance for `@Smooth`, whose implicit binders differ from those of `MorphismProperty`.
  have : MorphismProperty.RespectsLeft @Smooth @IsOpenImmersion :=
    MorphismProperty.Respects.toRespectsLeft
  have : MorphismProperty.RespectsRight @Smooth @IsOpenImmersion :=
    MorphismProperty.Respects.toRespectsRight
  exact mappingProperty_iff_of_openCover sq

end TauCeti.AlgebraicGeometry.Neron
