/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.CategoryTheory.Sites.LocallyFullyFaithful
public import Mathlib.CategoryTheory.Sites.Over
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Sites.Zariski.Pair
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# An open and an étale neighbourhood of its complement

Let `i : U ⟶ T` be an open immersion of schemes and `f : V ⟶ T` an étale morphism that is an
isomorphism over the complement of `U`: there is a morphism `z : Z ⟶ T` whose image contains
`T ∖ U` and for which the base change `V ×_T Z ⟶ Z` of `f` is an isomorphism, for example the
inclusion of a closed subscheme with underlying set `T ∖ U`. The square formed by `U`, `V`, `T` and
`U ×_T V` is then an elementary distinguished square of the Nisnevich topology.

Two morphisms to `V` with the same composite to `T` agree Zariski locally, away from the preimage of
`U` (`AlgebraicGeometry.Scheme.equalizer_sup_pullback_mem`), because `V ×_T V` is covered by the
preimage of `U` and the diagonal, which is open. This is the local hypothesis of
`CategoryTheory.Presieve.IsSheaf.existsUnique_map_eq_of_ofTwoArrows_mem`, which glues sections of a
sheaf over `U` and `V` to a section over `T`. The same holds for schemes over a base
(`AlgebraicGeometry.Scheme.equalizer_sup_pullback_mem_over`).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

/-- Let `i : U ⟶ T` be an open immersion and `f : V ⟶ T` an unramified morphism, and suppose that
the base change of `f` along a morphism `z : Z ⟶ T` with image containing the complement of `U` is a
monomorphism. If `k₁ k₂ : Y ⟶ V` have the same composite to `T`, then `Y` is covered by an open on
which `k₁` and `k₂` agree and an open whose image in `T` lies in `U`. -/
theorem equalizer_sup_pullback_mem {J : GrothendieckTopology Scheme.{u}}
    (hJ : zariskiTopology ≤ J) {U V T : Scheme.{u}} (i : U ⟶ T) (f : V ⟶ T)
    [IsOpenImmersion i] [FormallyUnramified f] [LocallyOfFiniteType f]
    {Z : Scheme.{u}} (z : Z ⟶ T) (hz : (Set.range i)ᶜ ⊆ Set.range z)
    [Mono (pullback.snd f z)] {Y : Scheme.{u}} (k₁ k₂ : Y ⟶ V) (hk : k₁ ≫ f = k₂ ≫ f) :
    Sieve.equalizer k₁ k₂ ⊔ (Sieve.generate (.singleton i)).pullback (k₁ ≫ f) ∈ J Y := by
  let d : Y ⟶ pullback f f := pullback.lift k₁ k₂ hk
  let W₁ : Y.Opens := d ⁻¹ᵁ (pullback.diagonal f).opensRange
  let W₂ : Y.Opens := (k₁ ≫ f) ⁻¹ᵁ i.opensRange
  have hW : W₁ ⊔ W₂ = ⊤ := by
    refine eq_top_iff.2 fun y _ ↦ TopologicalSpace.Opens.mem_sup.2 ?_
    by_cases hy : (k₁ ≫ f) y ∈ Set.range i
    · exact .inr hy
    · refine .inl (Scheme.Pullback.mem_range_diagonal_of_mono_pullback_snd f z ?_)
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc]
      exact hz hy
  refine GrothendieckTopology.superset_covering _ (Sieve.ofArrows_le_iff.2 ?_)
    (hJ _ (ofTwoArrows_mem_zariskiTopology hW))
  rintro (_ | _)
  · refine (Sieve.union_apply _).2 (.inl ?_)
    rw [Sieve.equalizer_apply]
    let l := IsOpenImmersion.lift (pullback.diagonal f) (W₁.ι ≫ d) (by
      rintro _ ⟨y, rfl⟩
      exact y.property)
    have hl : l ≫ pullback.diagonal f = W₁.ι ≫ d := IsOpenImmersion.lift_fac _ _ _
    have hl₁ := congrArg (· ≫ pullback.fst f f) hl
    have hl₂ := congrArg (· ≫ pullback.snd f f) hl
    simp only [d, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
      pullback.lift_fst, pullback.lift_snd] at hl₁ hl₂
    exact hl₁.symm.trans hl₂
  · refine (Sieve.union_apply _).2 (.inr ?_)
    rw [Sieve.pullback_apply, Sieve.generate_apply]
    exact ⟨U, IsOpenImmersion.lift i (W₂.ι ≫ k₁ ≫ f) (by
      rintro _ ⟨y, rfl⟩
      exact y.property), i, ⟨⟩, IsOpenImmersion.lift_fac _ _ _⟩

/-- The version of `AlgebraicGeometry.Scheme.equalizer_sup_pullback_mem` for schemes over a base `S`
and the topology `J.over S`. -/
theorem equalizer_sup_pullback_mem_over {J : GrothendieckTopology Scheme.{u}}
    (hJ : zariskiTopology ≤ J) {S : Scheme.{u}} {U V T : Over S} (i : U ⟶ T) (f : V ⟶ T)
    [IsOpenImmersion i.left] [FormallyUnramified f.left] [LocallyOfFiniteType f.left]
    {Z : Scheme.{u}} (z : Z ⟶ T.left) (hz : (Set.range i.left)ᶜ ⊆ Set.range z)
    [Mono (pullback.snd f.left z)] {Y : Over S} (k₁ k₂ : Y ⟶ V) (hk : k₁ ≫ f = k₂ ≫ f) :
    Sieve.equalizer k₁ k₂ ⊔ (Sieve.generate (.singleton i)).pullback (k₁ ≫ f) ∈ J.over S Y := by
  rw [GrothendieckTopology.mem_over_iff]
  refine GrothendieckTopology.superset_covering _ (fun A g hg ↦ ?_)
    (equalizer_sup_pullback_mem hJ i.left f.left z hz k₁.left k₂.left
      (by simpa using congrArg CommaMorphism.left hk))
  rw [Sieve.overEquiv_iff]
  refine (Sieve.union_apply _).2 (((Sieve.union_apply _).1 hg).imp (fun hg ↦ ?_) fun hg ↦ ?_)
  · rw [Sieve.equalizer_apply] at hg ⊢
    exact Over.OverMorphism.ext hg
  · rw [Sieve.pullback_apply, Sieve.generate_apply] at hg ⊢
    obtain ⟨_, l, _, ⟨⟩, hl⟩ := hg
    refine ⟨U, Over.homMk l ?_, i, ⟨⟩, Over.OverMorphism.ext hl⟩
    rw [← Over.w i, reassoc_of% hl]
    simp

end AlgebraicGeometry.Scheme
