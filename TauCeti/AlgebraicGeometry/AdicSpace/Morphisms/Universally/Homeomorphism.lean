/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Universally.Closed

/-!
# Universal homeomorphisms of adic spaces

A morphism of adic spaces is a *universal homeomorphism* when every base change of it is a
homeomorphism of underlying spaces. Fibre products of adic spaces need not exist, so, exactly as
for universal closedness (`TauCeti.AdicSpace.UniversallyClosed`, Huber 1996, Definition
1.3.2(i)), only the base changes that are known to exist are tested: `f : X ⟶ Y` is a universal
homeomorphism (`TauCeti.AdicSpace.IsUniversalHomeomorphism`) if it is locally of weakly finite type
and, for every adic morphism `g : Y' ⟶ Y` from a locally stably sheafy adic space `Y'` and every
pullback square of `f` along `g` in `AdicSpace`, the base change `X' ⟶ Y'` of `f` is a
homeomorphism of underlying spaces. This is `TauCeti.AdicSpace.universallyTopologically` for
homeomorphisms, and most results below are its general results specialised to homeomorphisms.
These fibre products exist (`TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_left`),
and testing all pullback squares is the same as testing the chosen fibre products `pullback f g`
(`TauCeti.AdicSpace.isUniversalHomeomorphism_iff`).

The clause "locally of weakly finite type" is built into the definition. Finite morphisms are of
weakly finite type (`TauCeti.AdicSpace.IsFinite.isWeaklyFiniteType`), in particular locally so
(`TauCeti.AdicSpace.IsWeaklyFiniteType.locallyOfWeaklyFiniteType`), so for finite morphisms this
clause holds automatically and only the condition on base changes remains. The definition is
therefore suited to finite universal homeomorphisms, as in the theorem that a finite universal
homeomorphism of adic spaces of finite type over a complete nonarchimedean field of characteristic
zero identifies completed residue fields. It does not express the notion of universal
homeomorphism without finiteness conditions, for instance between pre-adic spaces, that appears in
the statement that universal homeomorphisms of analytic adic spaces over `Spa(ℚ_p, ℤ_p)` induce
isomorphisms of diamonds (Scholze–Weinstein, Berkeley lectures, §10.2). The cusp normalization
`t ↦ (t², t³)` is the basic example of a finite universal homeomorphism, while
`Spa(L, O_L) ⟶ Spa(K, O_K)` for a nontrivial finite separable extension `L/K` is a homeomorphism
of one-point spaces that is not universal: its base change to a completed algebraic closure of `K`
has `[L : K]` points over one.

A map is a homeomorphism exactly when it is continuous, closed and bijective, and the underlying
maps of morphisms of adic spaces are continuous. So a universal homeomorphism is the same as a
universally closed morphism all of whose tested base changes are bijective, that is, one that
also satisfies `TauCeti.AdicSpace.universallyTopologically` for bijective maps, by
`isUniversalHomeomorphism_iff_universallyClosed_and_universallyTopologically_bijective`
in `TauCeti.AdicSpace`. This is the analogue for adic spaces of the description of universal
homeomorphisms of schemes as the universally closed, universally injective, surjective morphisms.

## Main definitions

* `TauCeti.AdicSpace.IsUniversalHomeomorphism`: universal homeomorphisms of adic spaces.

## Main results

* `TauCeti.AdicSpace.isUniversalHomeomorphism_iff_universallyTopologically`: universal
  homeomorphisms are `TauCeti.AdicSpace.universallyTopologically` for homeomorphisms.
* `TauCeti.AdicSpace.isUniversalHomeomorphism_iff_forall_isPullback`,
  `TauCeti.AdicSpace.isUniversalHomeomorphism_iff`: the defining condition, on all pullback
  squares and on the chosen fibre products `pullback f g`.
* `TauCeti.AdicSpace.IsUniversalHomeomorphism.isHomeomorph_of_isPullback`,
  `TauCeti.AdicSpace.IsUniversalHomeomorphism.isHomeomorph_pullback_snd`: the tested base changes
  of a universal homeomorphism are homeomorphisms.
* `TauCeti.AdicSpace.IsUniversalHomeomorphism.isHomeomorph`: a universal homeomorphism into a
  locally stably sheafy adic space is a homeomorphism of underlying spaces.
* `TauCeti.AdicSpace.IsUniversalHomeomorphism.universallyClosed` and
  `isUniversalHomeomorphism_iff_universallyClosed_and_universallyTopologically_bijective`:
  universal homeomorphisms are the universally closed morphisms whose tested base changes are
  bijective.
* `TauCeti.AdicSpace.IsUniversalHomeomorphism.of_isPullback`: universal homeomorphisms are stable
  under base change along adic morphisms from locally stably sheafy spaces.
* `TauCeti.AdicSpace.IsUniversalHomeomorphism.of_isIso`,
  `TauCeti.AdicSpace.IsUniversalHomeomorphism.comp`,
  `TauCeti.AdicSpace.IsUniversalHomeomorphism.isMultiplicative`,
  `TauCeti.AdicSpace.IsUniversalHomeomorphism.respectsIso`: isomorphisms are universal
  homeomorphisms, and universal homeomorphisms are stable under composition.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.3, Definition 1.3.2.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.6, Definition 8.54.
* P. Scholze and J. Weinstein, *Berkeley lectures on p-adic geometry*, Annals of Mathematics
  Studies 207 (2020), Lecture 10, §10.2.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AdicSpace

universe u

variable {X Y : AdicSpace.{u}}

/-- **Universal homeomorphisms of adic spaces**: `f : X ⟶ Y` is a *universal homeomorphism* if it
is locally of weakly finite type and, for every adic morphism `g : Y' ⟶ Y` from a locally stably
sheafy adic space `Y'` and every pullback square `IsPullback p q f g`, the base change
`q : X' ⟶ Y'` of `f` is a homeomorphism of underlying spaces. This is
`TauCeti.AdicSpace.universallyTopologically` for homeomorphisms.

These are the base changes along which Huber's fibre product exists
(`TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_left`), as in the definition of
universally closed morphisms (`TauCeti.AdicSpace.UniversallyClosed`). The type is
`MorphismProperty AdicSpace` written out, so that the predicate is visibly proposition-valued and
its namespace hosts the dot-notation API below. -/
def IsUniversalHomeomorphism : ∀ ⦃X Y : AdicSpace.{u}⦄, (X ⟶ Y) → Prop :=
  universallyTopologically @IsHomeomorph

/-- `TauCeti.AdicSpace.IsUniversalHomeomorphism` is `TauCeti.AdicSpace.universallyTopologically`
for homeomorphisms, so the general results on `universallyTopologically` apply to it. -/
theorem isUniversalHomeomorphism_iff_universallyTopologically (f : X ⟶ Y) :
    IsUniversalHomeomorphism f ↔ universallyTopologically @IsHomeomorph f :=
  Iff.rfl

/-- **Unfolding lemma for `TauCeti.AdicSpace.IsUniversalHomeomorphism`**: `f` is a universal
homeomorphism exactly when it is locally of weakly finite type and, in every pullback square
`IsPullback p q f g` with `g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the base change
`q : X' ⟶ Y'` is a homeomorphism of underlying spaces. -/
theorem isUniversalHomeomorphism_iff_forall_isPullback (f : X ⟶ Y) :
    IsUniversalHomeomorphism f ↔ LocallyOfWeaklyFiniteType f ∧
      ∀ ⦃X' Y' : AdicSpace.{u}⦄ (p : X' ⟶ X) (q : X' ⟶ Y') (g : Y' ⟶ Y),
        IsPullback p q f g → IsAdic g → Y'.IsLocallyStablySheafy → IsHomeomorph q.hom.base :=
  universallyTopologically_iff_forall_isPullback f

/-- A universal homeomorphism is locally of weakly finite type. -/
theorem IsUniversalHomeomorphism.locallyOfWeaklyFiniteType {f : X ⟶ Y}
    (hf : IsUniversalHomeomorphism f) : LocallyOfWeaklyFiniteType f :=
  universallyTopologically.locallyOfWeaklyFiniteType hf

/-- A universal homeomorphism is adic. -/
theorem IsUniversalHomeomorphism.isAdic {f : X ⟶ Y} (hf : IsUniversalHomeomorphism f) :
    IsAdic f :=
  universallyTopologically.isAdic hf

/-- **Base changes of a universal homeomorphism are homeomorphisms**: in a pullback square
`IsPullback p q f g` with `g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the base change
`q : X' ⟶ Y'` of a universal homeomorphism `f` is a homeomorphism of underlying spaces. -/
theorem IsUniversalHomeomorphism.isHomeomorph_of_isPullback {X' Y' : AdicSpace.{u}}
    {p : X' ⟶ X} {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (hf : IsUniversalHomeomorphism f)
    (hs : IsPullback p q f g) (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) :
    IsHomeomorph q.hom.base :=
  universallyTopologically.hom_base_of_isPullback hf hs hg hY'

/-- **The base changes tested by a universal homeomorphism exist**: the fibre product of a
universal homeomorphism `f` with an adic morphism `g : Y' ⟶ Y` from a locally stably sheafy space
exists in `AdicSpace` (Huber 1996, Proposition 1.2.2(b)). -/
theorem IsUniversalHomeomorphism.hasPullback {Y' : AdicSpace.{u}} {f : X ⟶ Y}
    (hf : IsUniversalHomeomorphism f) {g : Y' ⟶ Y} (hg : IsAdic g)
    (hY' : Y'.IsLocallyStablySheafy) : HasPullback f g :=
  universallyTopologically.hasPullback hf hg hY'

/-- The second projection `pullback.snd f g : X ×_Y Y' ⟶ Y'` of a universal homeomorphism `f`
along an adic morphism `g` from a locally stably sheafy space is a homeomorphism of underlying
spaces. -/
theorem IsUniversalHomeomorphism.isHomeomorph_pullback_snd {Y' : AdicSpace.{u}} {f : X ⟶ Y}
    {g : Y' ⟶ Y} [HasPullback f g] (hf : IsUniversalHomeomorphism f) (hg : IsAdic g)
    (hY' : Y'.IsLocallyStablySheafy) : IsHomeomorph (pullback.snd f g).hom.base :=
  universallyTopologically.pullback_snd_hom_base hf hg hY'

/-- In a pullback square `IsPullback p q f g`, the base change `q` is a homeomorphism of
underlying spaces exactly when the second projection of the chosen fibre product `pullback f g`
is. -/
theorem isHomeomorph_iff_isHomeomorph_pullback_snd {X' Y' : AdicSpace.{u}} {p : X' ⟶ X}
    {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} [HasPullback f g] (hs : IsPullback p q f g) :
    IsHomeomorph q.hom.base ↔ IsHomeomorph (pullback.snd f g).hom.base :=
  hom_base_iff_pullback_snd_hom_base_of_isPullback (fun he h ↦ h.comp he) hs

/-- **Universal homeomorphisms on the chosen fibre products**: `f` is a universal homeomorphism
exactly when it is locally of weakly finite type and, for every adic morphism `g : Y' ⟶ Y` from a
locally stably sheafy space, the second projection `pullback.snd f g` is a homeomorphism of
underlying spaces. The fibre product exists by
`TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_left`. -/
theorem isUniversalHomeomorphism_iff (f : X ⟶ Y) :
    IsUniversalHomeomorphism f ↔ LocallyOfWeaklyFiniteType f ∧
      ∀ ⦃Y' : AdicSpace.{u}⦄ (g : Y' ⟶ Y) [HasPullback f g], IsAdic g →
        Y'.IsLocallyStablySheafy → IsHomeomorph (pullback.snd f g).hom.base :=
  universallyTopologically_iff (fun he h ↦ h.comp he) f

/-- **A universal homeomorphism is a homeomorphism**: if `f : X ⟶ Y` is a universal
homeomorphism and `Y` is locally stably sheafy, then the underlying map of `f` is a
homeomorphism. -/
theorem IsUniversalHomeomorphism.isHomeomorph {f : X ⟶ Y} (hf : IsUniversalHomeomorphism f)
    (hY : Y.IsLocallyStablySheafy) : IsHomeomorph f.hom.base :=
  universallyTopologically.hom_base hf hY

/-- **A universal homeomorphism is universally closed**: homeomorphisms are closed maps. -/
theorem IsUniversalHomeomorphism.universallyClosed {f : X ⟶ Y}
    (hf : IsUniversalHomeomorphism f) : UniversallyClosed f :=
  (universallyClosed_iff_universallyTopologically f).mpr
    (universallyTopologically.mono (fun _ h ↦ h.isClosedMap) hf)

/-- **Universal homeomorphisms are the universally closed, universally bijective morphisms**:
`f` is a universal homeomorphism exactly when it is universally closed and satisfies
`TauCeti.AdicSpace.universallyTopologically` for bijective maps, that is, in every pullback square
`IsPullback p q f g` with `g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the base change
`q : X' ⟶ Y'` is bijective on underlying points. This is the analogue of the description of
universal homeomorphisms of schemes as the universally closed, universally injective, surjective
morphisms. -/
theorem isUniversalHomeomorphism_iff_universallyClosed_and_universallyTopologically_bijective
    (f : X ⟶ Y) :
    IsUniversalHomeomorphism f ↔
      UniversallyClosed f ∧ universallyTopologically (fun e ↦ Function.Bijective e) f := by
  -- a continuous map is a homeomorphism exactly when it is closed and bijective
  have h : IsUniversalHomeomorphism f ↔
      universallyTopologically (fun e ↦ IsClosedMap e ∧ Function.Bijective e) f :=
    ⟨.mono fun _ h ↦ ⟨h.isClosedMap, h.bijective⟩,
      .mono fun hc h ↦ isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨hc, h⟩⟩
  rw [h, universallyTopologically_and_iff, universallyClosed_iff_universallyTopologically]

/-- **Base-change stability of universal homeomorphisms**: in a pullback square
`IsPullback p q f g` with `f` a universal homeomorphism, `g : Y' ⟶ Y` adic and `Y'` locally
stably sheafy, the base change `q : X' ⟶ Y'` is a universal homeomorphism. -/
theorem IsUniversalHomeomorphism.of_isPullback {X' Y' : AdicSpace.{u}} {p : X' ⟶ X}
    {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (hf : IsUniversalHomeomorphism f)
    (hs : IsPullback p q f g) (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) :
    IsUniversalHomeomorphism q :=
  universallyTopologically.of_isPullback hf hs hg hY'

/-- **Isomorphisms are universal homeomorphisms**: every isomorphism `f : X ⟶ Y` of adic spaces
is a universal homeomorphism. -/
theorem IsUniversalHomeomorphism.of_isIso (f : X ⟶ Y) [IsIso f] : IsUniversalHomeomorphism f :=
  universallyTopologically.of_isIso id f

/-- **Composition of universal homeomorphisms**: if `f : X ⟶ Y` and `g : Y ⟶ Z` are universal
homeomorphisms, then so is `f ≫ g`. -/
theorem IsUniversalHomeomorphism.comp {Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsUniversalHomeomorphism f) (hg : IsUniversalHomeomorphism g) :
    IsUniversalHomeomorphism (f ≫ g) :=
  universallyTopologically.comp (fun hf hg ↦ hg.comp hf) hf hg

/-- Universal homeomorphisms are stable under composition. -/
instance IsUniversalHomeomorphism.isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition IsUniversalHomeomorphism.{u} where
  comp_mem _ _ hf hg := hf.comp hg

/-- **Identities are universal homeomorphisms.** -/
instance IsUniversalHomeomorphism.containsIdentities :
    MorphismProperty.ContainsIdentities IsUniversalHomeomorphism.{u} where
  id_mem X := of_isIso (𝟙 X)

/-- Universal homeomorphisms form a multiplicative class: they contain identities and are stable
under composition. -/
instance IsUniversalHomeomorphism.isMultiplicative :
    MorphismProperty.IsMultiplicative IsUniversalHomeomorphism.{u} where

/-- Being a universal homeomorphism is invariant under isomorphisms of the source and of the
target. -/
instance IsUniversalHomeomorphism.respectsIso :
    MorphismProperty.RespectsIso IsUniversalHomeomorphism.{u} :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f _ ↦ of_isIso f

end TauCeti.AdicSpace
