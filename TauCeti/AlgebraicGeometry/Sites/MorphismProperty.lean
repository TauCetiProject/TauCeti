/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Mathlib.CategoryTheory.MorphismProperty.Local

/-!
# Locality of morphism properties for the precoverage of a morphism property

For a property `Q` of morphisms of schemes, `Scheme.precoverage Q` is the precoverage by jointly
surjective families of morphisms with `Q`. This file records what locality on the source or on the
target for such a precoverage gives under mild conditions on `Q`: that it contains identities, that
its precoverage is stable under base change, or that it is local at the source for the Zariski
topology, as each result requires.

Adjoining the identity of `U` to a morphism `e : U' ⟶ U` with `Q` gives a covering family `{e, 𝟙 U}`
of `U` whenever `Q` contains identities. So a property `P` local at the source for
`Scheme.precoverage Q` is stable under precomposition with morphisms with `Q`, and a property local
at the target is stable under base change along them, although `e` need not be surjective.

## Main results

* `AlgebraicGeometry.Scheme.ofArrows_pair_mem_precoverage`: two morphisms with `Q` whose images
  cover a scheme form a covering family of `Scheme.precoverage Q`.
* `CategoryTheory.MorphismProperty.respectsLeft_of_isLocalAtSource_precoverage`: source locality
  for `Scheme.precoverage Q` gives stability under precomposition with morphisms with `Q`.
* `CategoryTheory.MorphismProperty.isStableUnderBaseChangeAgainst_of_isLocalAtTarget_precoverage`:
  target locality for `Scheme.precoverage Q` gives stability under base change along morphisms with
  `Q`.
* `CategoryTheory.MorphismProperty.of_isPullback_pair_of_isLocalAtSource_precoverage`: a source
  local property can be checked on the base changes of a two-member covering family of any scheme
  to which the source maps.
* `CategoryTheory.MorphismProperty.isLocalAtSource_precoverage_of_comp_surjective`: source locality
  for `Scheme.precoverage Q` from descent along a single surjective morphism with `Q`.

## Implementation notes

These precoverage lemmas are adapted from the file `Sites/MorphismProperty.lean` of the closed Tau
Ceti GitHub PR #42682 (branch `roadmap/isalgebraicspace-pullback-worker-60` of `mo271/TauCeti`,
commit `198e214`), by another Tau Ceti contributor.
-/

public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

/-- Two morphisms `e₁ : U₁ ⟶ U` and `e₂ : U₂ ⟶ U` with `Q` whose images cover `U` form a covering
family of `U` for `Scheme.precoverage Q`. -/
theorem ofArrows_pair_mem_precoverage {Q : MorphismProperty Scheme.{u}}
    {U₁ U₂ U : Scheme.{u}} (e₁ : U₁ ⟶ U) (e₂ : U₂ ⟶ U) (he₁ : Q e₁) (he₂ : Q e₂)
    (hcov : ∀ x : U, x ∈ Set.range e₁ ∨ x ∈ Set.range e₂) :
    Presieve.ofArrows (fun b : Bool ↦ cond b U₁ U₂)
      (fun b ↦ match b with | true => e₁ | false => e₂) ∈ Scheme.precoverage Q U :=
  (Scheme.ofArrows_mem_precoverage_iff Q).mpr
    ⟨fun x ↦ (hcov x).elim (fun hx ↦ ⟨true, hx⟩) fun hx ↦ ⟨false, hx⟩, by
      rintro (_ | _); exacts [he₂, he₁]⟩

end AlgebraicGeometry.Scheme

namespace CategoryTheory.MorphismProperty

open AlgebraicGeometry

variable {P Q : MorphismProperty Scheme.{u}}

/-- A property local at the source for `Scheme.precoverage Q` holds for every morphism out of an
empty scheme, which the empty family covers. -/
theorem of_isEmpty_of_isLocalAtSource_precoverage (Q : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource (Scheme.precoverage Q)] {U V : Scheme.{u}} (f : U ⟶ V) [IsEmpty U] : P f :=
  IsLocalAtSource.of_forall_comp (Scheme.bot_mem_precoverage Q U) fun _ _ hg ↦ False.elim hg

/-- If `P` is local at the source for `Scheme.precoverage Q` and `Q` contains identities, then `P`
is stable under precomposition with morphisms with `Q`. -/
theorem respectsLeft_of_isLocalAtSource_precoverage (P Q : MorphismProperty Scheme.{u})
    [Q.ContainsIdentities] [P.IsLocalAtSource (Scheme.precoverage Q)] : P.RespectsLeft Q where
  precomp e he _ hf := IsLocalAtSource.comp
    (Scheme.ofArrows_pair_mem_precoverage e (𝟙 _) he (Q.id_mem _) fun x ↦ .inr ⟨x, rfl⟩)
    e (.mk true) hf

/-- If `P` is local at the target for `Scheme.precoverage Q` and `Q` contains identities, then `P`
is stable under base change along morphisms with `Q`. -/
theorem isStableUnderBaseChangeAgainst_of_isLocalAtTarget_precoverage
    (P Q : MorphismProperty Scheme.{u}) [Q.ContainsIdentities]
    [P.IsLocalAtTarget (Scheme.precoverage Q)] : P.IsStableUnderBaseChangeAgainst Q where
  isStableUnderBaseChangeAlong {_ _} e he := ⟨fun sq hf ↦
    have := sq.hasPullback
    (P.cancel_left_of_respectsIso sq.isoPullback.inv _).mp <| by
      rw [sq.isoPullback_inv_snd]
      exact IsLocalAtTarget.pullbackSnd
        (Scheme.ofArrows_pair_mem_precoverage e (𝟙 _) he (Q.id_mem _) fun x ↦ .inr ⟨x, rfl⟩)
        (.mk true) hf⟩

/-- Let `Scheme.precoverage Q` be stable under base change, let `e₁ : U₁ ⟶ Z` and `e₂ : U₂ ⟶ Z`
be morphisms with `Q` whose images cover `Z`, and let `q : X ⟶ Z`. A property `P` local at the
source for `Scheme.precoverage Q` holds for `g : X ⟶ Y` as soon as it holds for the composites of
`g` with the base changes `p₁`, `p₂` of `e₁`, `e₂` along `q`. -/
theorem of_isPullback_pair_of_isLocalAtSource_precoverage
    [P.IsLocalAtSource (Scheme.precoverage Q)] [(Scheme.precoverage Q).IsStableUnderBaseChange]
    {U₁ U₂ W₁ W₂ X Y Z : Scheme.{u}} {q : X ⟶ Z} {g : X ⟶ Y} {e₁ : U₁ ⟶ Z} {e₂ : U₂ ⟶ Z}
    {p₁ : W₁ ⟶ X} {r₁ : W₁ ⟶ U₁} {p₂ : W₂ ⟶ X} {r₂ : W₂ ⟶ U₂}
    (he₁ : Q e₁) (he₂ : Q e₂) (hcov : ∀ z : Z, z ∈ Set.range e₁ ∨ z ∈ Set.range e₂)
    (sq₁ : IsPullback p₁ r₁ q e₁) (sq₂ : IsPullback p₂ r₂ q e₂)
    (h₁ : P (p₁ ≫ g)) (h₂ : P (p₂ ≫ g)) : P g := by
  have hpb : Presieve.ofArrows (fun b : Bool ↦ cond b W₁ W₂)
      (fun b ↦ match b with | true => p₁ | false => p₂) ∈ Scheme.precoverage Q X :=
    Precoverage.mem_coverings_of_isPullback _
      (Scheme.ofArrows_pair_mem_precoverage e₁ e₂ he₁ he₂ hcov) q _
      (fun b ↦ match b with | true => r₁ | false => r₂)
      (fun b ↦ match b with | true => sq₁ | false => sq₂)
  refine IsLocalAtSource.of_forall_comp hpb ?_
  rintro _ _ ⟨_ | _⟩
  exacts [h₂, h₁]

/-- **Source locality from descent along one surjection.** Let `Q` be local at the source for the
Zariski topology, and let `P` be local at the source for the Zariski topology and stable under
precomposition with morphisms with `Q`. If `P f` follows from `P (g ≫ f)` for every surjective
`g` with `Q`, then `P` is local at the source for `Scheme.precoverage Q`: the members of a covering
family assemble into a single surjective morphism with `Q` out of their coproduct. -/
theorem isLocalAtSource_precoverage_of_comp_surjective [IsZariskiLocalAtSource P]
    [IsZariskiLocalAtSource Q] [P.RespectsLeft Q] [P.HasOfPrecompProperty (@Surjective ⊓ Q)] :
    P.IsLocalAtSource (Scheme.precoverage Q) := by
  refine IsLocalAtSource.mk_of_small.{u}
    (fun 𝒰 hf i ↦ RespectsLeft.precomp _ (Scheme.Cover.map_prop 𝒰 i) _ hf) fun {X _ f} 𝒰 h ↦
      HasOfPrecompProperty.of_precomp (W' := @Surjective ⊓ Q) (Sigma.desc 𝒰.f) f
        ⟨?_, IsZariskiLocalAtSource.sigmaDesc (Scheme.Cover.map_prop 𝒰)⟩ ?_
  · exact Surjective.sigmaDesc_of_union_range_eq_univ (Scheme.Cover.iUnion_range 𝒰)
  · have hdesc : Sigma.desc 𝒰.f ≫ f = Sigma.desc fun i ↦ 𝒰.f i ≫ f := by ext; simp
    exact hdesc ▸ IsZariskiLocalAtSource.sigmaDesc h

end CategoryTheory.MorphismProperty
