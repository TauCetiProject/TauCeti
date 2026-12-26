/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.AlgebraicGeometry.FiniteEtale.Exactness
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import TauCeti.AlgebraicGeometry.FiniteEtale.MorphismProperty
import TauCeti.CategoryTheory.Functor.FullOfGraph
import TauCeti.Topology.Connected.Clopen

/-!
# Base change of finite étale schemes along geometrically connected morphisms

Let `f : T ⟶ S` be a universally open geometrically connected morphism, for instance the
projection `X ×_k L ⟶ X` for a scheme `X` over a separably closed field `k` and a field extension
`L / k`. We show that base change of finite étale schemes along `f` is fully faithful, with no
hypothesis on `S`.

An open surjective map `g : Y' ⟶ Y` with connected fibres is a quotient map, and every clopen
subset of `Y'` is a union of fibres, so `U ↦ g ⁻¹' U` is a bijection from the clopen subsets of
`Y` onto those of `Y'`
(`Topology.IsCoinducing.exists_isClopen_preimage_eq_of_isPreconnected`). Applied to the
projection `Y ×_S T ⟶ Y`, this says that every subobject of a base change `Y ×_S T` is the base
change of a subobject of `Y`
(`TauCeti.FiniteEtaleScheme.exists_mono_pullback_iso_of_geometricallyConnected`). A morphism of
finite étale schemes is an open and closed subscheme of the fibre product, namely its graph, so it
descends too.

## Main results

* `TauCeti.FiniteEtaleScheme.exists_mono_pullback_iso_of_geometricallyConnected`: subobjects of
  base changes descend.
* `TauCeti.FiniteEtaleScheme.full_pullback_of_geometricallyConnected`: base change along `f` is
  full. It is faithful because `f` is surjective (`TauCeti.FiniteEtaleScheme.faithful_pullback`).
* `TauCeti.FiniteEtaleScheme.fullyFaithfulPullbackOfGeometricallyConnected`: the resulting
  bijection on morphisms.

## References

* A. Grothendieck, *SGA 1*, Exposé X, Corollary 1.8.
* [The Stacks Project, Lemma 33.7.6](https://stacks.math.columbia.edu/tag/0363).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T : Scheme.{u}}

/-- **Subobjects of base changes descend.** Let `f : T ⟶ S` be universally open and geometrically
connected and `Y` finite étale over `S`. Every monomorphism `j : W ⟶ Y ×_S T` of finite étale
`T`-schemes is, up to isomorphism, the base change of a monomorphism `i : V ⟶ Y` of finite étale
`S`-schemes. -/
theorem exists_mono_pullback_iso_of_geometricallyConnected (f : T ⟶ S) [GeometricallyConnected f]
    [UniversallyOpen f] (Y : FiniteEtaleScheme S) {W : FiniteEtaleScheme T}
    (j : W ⟶ (pullback f).obj Y) [Mono j] :
    ∃ (V : FiniteEtaleScheme S) (i : V ⟶ Y) (e : (pullback f).obj V ≅ W),
      Mono i ∧ e.hom ≫ j = (pullback f).map i := by
  -- The scheme `((pullback f).obj Y).obj.left` is by definition `Limits.pullback Y.obj.hom f`. The
  -- projection `g` is stated on the former, because `j` maps into it, and the instances for the
  -- projection are found on the latter.
  let g : ((pullback f).obj Y).obj.left ⟶ Y.obj.left := Limits.pullback.fst Y.obj.hom f
  have : GeometricallyConnected g :=
    inferInstanceAs (GeometricallyConnected (Limits.pullback.fst Y.obj.hom f))
  have hg : Topology.IsQuotientMap g :=
    (Limits.pullback.fst Y.obj.hom f).isOpenMap.isQuotientMap g.continuous g.surjective
  have hj : IsClopen (Set.range j.hom.left) :=
    ⟨j.hom.left.isClosedMap.isClosed_range, j.hom.left.isOpenEmbedding.isOpen_range⟩
  obtain ⟨U, hU, hUj⟩ := hg.isCoinducing.exists_isClopen_preimage_eq_of_isPreconnected
    (fun y ↦ (g.isConnected_preimage_singleton y).isPreconnected) hj
  let i := clopenSubschemeι (Y := Y) ⟨U, hU.isOpen⟩ hU.isClosed
  -- The base change of `i` is an open immersion with image `g ⁻¹' U`, the image of `j`.
  have hrange : Set.range ((pullback f).map i).hom.left = Set.range j.hom.left := by
    have h := Scheme.image_preimage_eq_of_isPullback
      (Over.isPullback_pullback_map_left f i.hom).flip Set.univ
    rw [Set.preimage_univ, Set.image_univ, Set.image_univ, range_clopenSubschemeι_hom_left] at h
    rw [pullback_map_hom, ← hUj]
    exact h
  let e := IsOpenImmersion.isoOfRangeEq ((pullback f).map i).hom.left j.hom.left hrange
  have he : e.hom ≫ j.hom.left = ((pullback f).map i).hom.left :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange
  refine ⟨_, i, ObjectProperty.isoMk _ (Over.isoMk e ?_), inferInstance, ?_⟩
  · rw [← Over.w j.hom, reassoc_of% he, Over.w]
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext he)

/-- **Base change along a geometrically connected morphism is full.** If `f : T ⟶ S` is
universally open and geometrically connected, every morphism `Y ×_S T ⟶ Y' ×_S T` over `T` between
base changes of finite étale `S`-schemes is the base change of a morphism `Y ⟶ Y'` over `S`. -/
instance full_pullback_of_geometricallyConnected (f : T ⟶ S) [GeometricallyConnected f]
    [UniversallyOpen f] : (pullback f).Full :=
  -- `pullback f` reflects isomorphisms: it is faithful, and finite étale schemes over `S` form a
  -- balanced category.
  Functor.full_of_exists_iso_of_isSplitMono _ fun Y _ j _ ↦
    have ⟨V, i, e, _, he⟩ := exists_mono_pullback_iso_of_geometricallyConnected f Y j
    ⟨V, i, e, he⟩

/-- **Base change along a geometrically connected morphism is fully faithful.** If `f : T ⟶ S` is
universally open and geometrically connected, base change along `f` is a bijection from the
morphisms `Y ⟶ Y'` of finite étale `S`-schemes to the morphisms `Y ×_S T ⟶ Y' ×_S T` over `T`. -/
noncomputable def fullyFaithfulPullbackOfGeometricallyConnected (f : T ⟶ S)
    [GeometricallyConnected f] [UniversallyOpen f] : (pullback f).FullyFaithful :=
  .ofFullyFaithful _

end TauCeti.FiniteEtaleScheme
