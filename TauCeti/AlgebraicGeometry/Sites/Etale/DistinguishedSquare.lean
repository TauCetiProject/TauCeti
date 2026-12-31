/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.LocallyFullyFaithful
public import Mathlib.CategoryTheory.Sites.Over
import TauCeti.AlgebraicGeometry.Over.Opens
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Sites.Zariski.Pair
import TauCeti.CategoryTheory.Sites.Over.Basic
import TauCeti.CategoryTheory.Sites.Sieves.Basic

/-!
# An open and an étale neighbourhood of its complement

Let `i : U ⟶ T` be an open immersion of schemes and `f : V ⟶ T` an étale morphism that is an
isomorphism over the complement of `U`: there is a morphism `z : Z ⟶ T` whose image contains
`T ∖ U` and for which the base change `V ×_T Z ⟶ Z` of `f` is an isomorphism, for example the
inclusion of a closed subscheme with underlying set `T ∖ U`. The square formed by `U`, `V`, `T` and
`U ×_T V` is then an elementary distinguished square of the Nisnevich topology.

Two morphisms to `V` with the same composite to `T` agree Zariski locally, away from the preimage of
`U` (`AlgebraicGeometry.Scheme.equalizer_sup_pullback_mem_over`), because `V ×_T V` is covered by
the preimage of `U` and the diagonal, which is open. This is the local hypothesis of
`CategoryTheory.Presieve.IsSheaf.existsUnique_map_eq_of_ofTwoArrows_mem`, which glues sections of a
sheaf over `U` and `V` to a section over `T`.
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme

/-- Let `i : U ⟶ T` be an open immersion of `S`-schemes and `f : V ⟶ T` an unramified morphism, and
suppose that the base change of `f` along a morphism `z : Z ⟶ T` with image containing the
complement of `U` is a monomorphism. If `k₁ k₂ : Y ⟶ V` have the same composite to `T`, then `Y` is
covered by an open on which `k₁` and `k₂` agree and an open whose image in `T` lies in `U`. -/
theorem equalizer_sup_pullback_mem_over {J : GrothendieckTopology Scheme.{u}}
    (hJ : zariskiTopology ≤ J) {S : Scheme.{u}} {U V T : Over S} (i : U ⟶ T) (f : V ⟶ T)
    [IsOpenImmersion i.left] [FormallyUnramified f.left] [LocallyOfFiniteType f.left]
    {Z : Scheme.{u}} (z : Z ⟶ T.left) (hz : (Set.range i.left)ᶜ ⊆ Set.range z)
    [Mono (pullback.snd f.left z)] {Y : Over S} (k₁ k₂ : Y ⟶ V) (hk : k₁ ≫ f = k₂ ≫ f) :
    Sieve.equalizer k₁ k₂ ⊔ (Sieve.generate (.singleton i)).pullback (k₁ ≫ f) ∈ J.over S Y := by
  let d : Y.left ⟶ pullback f.left f.left :=
    pullback.lift k₁.left k₂.left (by simpa using congrArg CommaMorphism.left hk)
  let W₁ : Y.left.Opens := d ⁻¹ᵁ (pullback.diagonal f.left).opensRange
  let W₂ : Y.left.Opens := (k₁ ≫ f).left ⁻¹ᵁ i.left.opensRange
  have hW : W₁ ⊔ W₂ = ⊤ := by
    refine eq_top_iff.2 fun y _ ↦ TopologicalSpace.Opens.mem_sup.2 ?_
    by_cases hy : (k₁ ≫ f).left y ∈ Set.range i.left
    · exact .inr hy
    · refine .inl (Scheme.Pullback.mem_range_diagonal_of_mono_pullback_snd f.left z ?_)
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc, ← Over.comp_left]
      exact hz hy
  refine GrothendieckTopology.superset_covering _ (Sieve.ofArrows_le_iff.2 ?_)
    ((J.ofTwoArrows_mem_over_iff (overOpensι Y W₁) (overOpensι Y W₂)).2
      (hJ _ (ofTwoArrows_mem_zariskiTopology hW)))
  rintro (_ | _)
  · refine (Sieve.union_apply _).2 (.inl ?_)
    rw [Sieve.equalizer_apply]
    refine Over.OverMorphism.ext ?_
    let l := IsOpenImmersion.lift (pullback.diagonal f.left) (W₁.ι ≫ d) (by
      rintro _ ⟨y, rfl⟩
      exact y.property)
    have hl : l ≫ pullback.diagonal f.left = W₁.ι ≫ d := IsOpenImmersion.lift_fac _ _ _
    have hl₁ := congrArg (· ≫ pullback.fst f.left f.left) hl
    have hl₂ := congrArg (· ≫ pullback.snd f.left f.left) hl
    simp only [d, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id,
      pullback.lift_fst, pullback.lift_snd] at hl₁ hl₂
    exact hl₁.symm.trans hl₂
  · let l := IsOpenImmersion.lift i.left (W₂.ι ≫ (k₁ ≫ f).left) (by
      rintro _ ⟨y, rfl⟩
      exact y.property)
    have hl : l ≫ i.left = W₂.ι ≫ (k₁ ≫ f).left := IsOpenImmersion.lift_fac _ _ _
    let g : overOpens Y W₂ ⟶ U := Over.homMk l (by
      dsimp only [overOpens, Over.mk_hom]
      rw [← Over.w i, reassoc_of% hl, Over.w])
    refine (Sieve.union_apply _).2 (.inr ?_)
    rw [Sieve.pullback_apply, Sieve.generate_apply]
    exact ⟨U, g, i, ⟨⟩, Over.OverMorphism.ext hl⟩

end AlgebraicGeometry.Scheme
