/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Exactness
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import TauCeti.AlgebraicGeometry.FiniteEtale.MorphismProperty
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Connected
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.CategoryTheory.Functor.FullOfGraph

/-!
# Full faithfulness of base change of finite étale schemes from open and closed subsets

Let `f : T ⟶ S` be a morphism of schemes. For a finite étale `S`-scheme `Y`, the subobjects of `Y`
are its open and closed subschemes. Two morphisms `Y ⟶ Y'` agree on an open and closed subscheme of
`Y`, and the graph of a morphism is an open and closed subscheme of `Y ×_S Y'`. So base change of
finite étale schemes along `f` is fully faithful as soon as, for every finite étale `S`-scheme `Y`,
taking inverse images along the projection `Y ×_S T ⟶ Y` is a bijection from the open and closed
subsets of `Y` to those of `Y ×_S T`. No hypothesis on `f` is needed.

## Main results

* `TauCeti.FiniteEtaleScheme.exists_mono_pullback_iso_of_isClopen`: a subobject of a base change
  `Y ×_S T` whose image is the inverse image of an open and closed subset of `Y` descends to `Y`.
* `TauCeti.FiniteEtaleScheme.faithful_pullback_of_injOn_isClopen`: faithfulness.
* `TauCeti.FiniteEtaleScheme.fullyFaithfulPullbackOfBijOnIsClopen`: full faithfulness.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.FiniteEtaleScheme

variable {S T : Scheme.{u}}

/-- **Descent of subobjects.** Let `f : T ⟶ S` be a morphism, `Y` finite étale over `S` and
`j : W ⟶ Y ×_S T` a monomorphism of finite étale `T`-schemes. If the image of `j` is the inverse
image of an open and closed subset of `Y`, then `j` is, up to isomorphism, the base change of a
monomorphism `i : V ⟶ Y` of finite étale `S`-schemes. -/
theorem exists_mono_pullback_iso_of_isClopen (f : T ⟶ S) (Y : FiniteEtaleScheme S)
    {W : FiniteEtaleScheme T} (j : W ⟶ (pullback f).obj Y) [Mono j] {U : Set Y.obj.left}
    (hU : IsClopen U) (hUj : Limits.pullback.fst Y.obj.hom f ⁻¹' U = Set.range j.hom.left) :
    ∃ (V : FiniteEtaleScheme S) (i : V ⟶ Y) (e : (pullback f).obj V ≅ W),
      Mono i ∧ e.hom ≫ j = (pullback f).map i := by
  let i := clopenSubschemeι (Y := Y) ⟨U, hU.isOpen⟩ hU.isClosed
  -- The base change of `i` is an open immersion with image the inverse image of `U`, which is the
  -- image of `j`.
  have hrange : Set.range ((pullback f).map i).hom.left = Set.range j.hom.left := by
    have h := Scheme.Pullback.range_fst_of_isPullback (Over.isPullback_pullback_map_left f i.hom)
    rw [range_clopenSubschemeι_hom_left] at h
    rw [pullback_map_hom, ← hUj]
    exact h
  let e := IsOpenImmersion.isoOfRangeEq ((pullback f).map i).hom.left j.hom.left hrange
  have he : e.hom ≫ j.hom.left = ((pullback f).map i).hom.left :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange
  refine ⟨_, i, ObjectProperty.isoMk _ (Over.isoMk e ?_), inferInstance, ?_⟩
  · rw [← Over.w j.hom, reassoc_of% he, Over.w]
  · exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext he)

/-- **Faithfulness from open and closed subsets.** Let `f : T ⟶ S` be a morphism such that, for
every finite étale `S`-scheme `Y`, an open and closed subset of `Y` is determined by its inverse
image in `Y ×_S T`. Then base change of finite étale schemes along `f` is faithful. -/
theorem faithful_pullback_of_injOn_isClopen (f : T ⟶ S)
    (h : ∀ Y : FiniteEtaleScheme S, Set.InjOn
      (fun U : Set Y.obj.left ↦ Limits.pullback.fst Y.obj.hom f ⁻¹' U) {U | IsClopen U}) :
    (pullback f).Faithful := by
  refine ⟨fun {Y Y'} a b hab ↦ ?_⟩
  -- `a` and `b` agree on an open and closed subset `E` of `Y`, whose inverse image is everything.
  obtain ⟨E, hE, hEq⟩ := AlgebraicGeometry.exists_isClopen_forall_comp_eq_iff_range_subset
    Y'.obj.hom ((Over.w a.hom).trans (Over.w b.hom).symm)
  have hfst : Limits.pullback.fst Y.obj.hom f ≫ a.hom.left =
      Limits.pullback.fst Y.obj.hom f ≫ b.hom.left := by
    have hmap (c : Y ⟶ Y') : ((pullback f).map c).hom.left ≫ Limits.pullback.fst Y'.obj.hom f =
        Limits.pullback.fst Y.obj.hom f ≫ c.hom.left := by
      rw [pullback_map_hom]
      exact (Over.isPullback_pullback_map_left f c.hom).w
    rw [← hmap a, ← hmap b, hab]
  have huniv : E = Set.univ := h Y hE isClopen_univ <|
    (Set.preimage_eq_univ_iff.mpr ((hEq _).mp hfst)).trans Set.preimage_univ.symm
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  simpa using (hEq (𝟙 _)).mpr (huniv ▸ Set.subset_univ _)

/-- **Full faithfulness from open and closed subsets.** Let `f : T ⟶ S` be a morphism such that, for
every finite étale `S`-scheme `Y`, taking inverse images along the projection `Y ×_S T ⟶ Y` is a
bijection from the open and closed subsets of `Y` to those of `Y ×_S T`. Then base change along `f`
is a bijection from the morphisms between two finite étale `S`-schemes to the morphisms between
their base changes to `T`. -/
noncomputable def fullyFaithfulPullbackOfBijOnIsClopen (f : T ⟶ S)
    (h : ∀ Y : FiniteEtaleScheme S, Set.BijOn
      (fun U : Set Y.obj.left ↦ Limits.pullback.fst Y.obj.hom f ⁻¹' U)
      {U | IsClopen U} {U | IsClopen U}) : (pullback f).FullyFaithful :=
  have : (pullback f).Faithful := faithful_pullback_of_injOn_isClopen f fun Y ↦ (h Y).injOn
  have : (pullback f).Full := Functor.full_of_exists_iso_of_isSplitMono _ fun Y _ j _ ↦
    have ⟨_, hU, hUj⟩ := (h Y).surjOn
      ⟨j.hom.left.isClosedMap.isClosed_range, j.hom.left.isOpenEmbedding.isOpen_range⟩
    have ⟨V, i, e, _, he⟩ := exists_mono_pullback_iso_of_isClopen f Y j hU hUj
    ⟨V, i, e, he⟩
  .ofFullyFaithful _

end TauCeti.FiniteEtaleScheme
