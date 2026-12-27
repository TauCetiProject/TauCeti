/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Universally.Topologically

/-!
# Universally closed morphisms of adic spaces

Fibre products of adic spaces need not exist, so Huber's definition of universal closedness
(Huber 1996, Definition 1.3.2(i)) only tests the base changes that are known to exist. A morphism
`f : X ⟶ Y` of adic spaces is *universally closed* (`TauCeti.AdicSpace.UniversallyClosed`) if it
is locally of weakly finite type and, for every adic morphism `g : Y' ⟶ Y` from a locally stably
sheafy adic space `Y'` and every pullback square of `f` along `g` in `AdicSpace`, the base change
`X' ⟶ Y'` of `f` has closed underlying map. These are the base changes along which Huber's fibre
product exists (`TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_left`); following
Wedhorn (Definition 8.54), the test spaces are the locally stably sheafy ones, which Huber's
standing hypothesis (1.1.1) makes automatic. This is
`TauCeti.AdicSpace.universallyTopologically` for closed maps, and the results below other than
`TauCeti.AdicSpace.UniversallyClosed.of_isEmpty` are its general results specialised to closed
maps.

Quantifying over all pullback squares is the same as testing the chosen fibre product
`pullback f g`, since pullbacks are unique up to unique isomorphism
(`TauCeti.AdicSpace.universallyClosed_iff`). Universal closedness is the third condition in
Huber's definition of proper morphisms (Huber 1996, Definition 1.3.2(ii)). It is strictly stronger
than closedness of the underlying map: the structure map of the closed unit disc over a
nonarchimedean field is closed, its target being a point, but it is not universally closed (Huber
1996, §1.3).

## Main definitions

* `TauCeti.AdicSpace.UniversallyClosed`: universally closed morphisms of adic spaces.

## Main results

* `TauCeti.AdicSpace.universallyClosed_iff_universallyTopologically`: universal closedness is
  `TauCeti.AdicSpace.universallyTopologically` for closed maps.
* `TauCeti.AdicSpace.universallyClosed_iff_forall_isPullback`: the defining condition, on all
  pullback squares.
* `TauCeti.AdicSpace.universallyClosed_iff`: the defining condition, read on the chosen fibre
  products `pullback f g`.
* `TauCeti.AdicSpace.UniversallyClosed.isClosedMap_of_isPullback`,
  `TauCeti.AdicSpace.UniversallyClosed.isClosedMap_pullback_snd`: base changes of a universally
  closed morphism along adic morphisms from locally stably sheafy spaces are closed maps, and such
  base changes exist (`TauCeti.AdicSpace.UniversallyClosed.hasPullback`).
* `TauCeti.AdicSpace.UniversallyClosed.isClosedMap`: a universally closed morphism into a locally
  stably sheafy adic space has closed underlying map.
* `TauCeti.AdicSpace.UniversallyClosed.of_isPullback`: universal closedness is stable under base
  change along adic morphisms from locally stably sheafy spaces.
* `TauCeti.AdicSpace.UniversallyClosed.of_isIso`, `TauCeti.AdicSpace.UniversallyClosed.of_isEmpty`:
  isomorphisms, in particular identities, and morphisms out of the empty adic space are universally
  closed.
* `TauCeti.AdicSpace.UniversallyClosed.of_comp_of_surjective`: if `f ≫ g` is universally closed, `f`
  is surjective on points and `g` is locally of weakly finite type, then `g` is universally closed.
* `TauCeti.AdicSpace.UniversallyClosed.comp`,
  `TauCeti.AdicSpace.UniversallyClosed.isMultiplicative`,
  `TauCeti.AdicSpace.UniversallyClosed.respectsIso`: universal closedness is stable under
  composition, so in particular invariant under isomorphisms of the source and of the target.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.3, Definition 1.3.2.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.6, Definition 8.54.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AdicSpace

universe u

variable {X Y : AdicSpace.{u}}

/-- **Universally closed morphisms of adic spaces** (Huber 1996, Definition 1.3.2(i)):
`f : X ⟶ Y` is *universally closed* if it is locally of weakly finite type and, for every adic
morphism `g : Y' ⟶ Y` from a locally stably sheafy adic space `Y'` and every pullback square
`IsPullback p q f g`, the base change `q : X' ⟶ Y'` of `f` has closed underlying map. This is
`TauCeti.AdicSpace.universallyTopologically` for closed maps.

The type is `MorphismProperty AdicSpace` written out, so that `UniversallyClosed` is visibly
proposition-valued and its namespace hosts the dot-notation API below. -/
def UniversallyClosed : ∀ ⦃X Y : AdicSpace.{u}⦄, (X ⟶ Y) → Prop :=
  universallyTopologically @IsClosedMap

/-- `TauCeti.AdicSpace.UniversallyClosed` is `TauCeti.AdicSpace.universallyTopologically` for
closed maps, so the general results on `universallyTopologically` apply to it. -/
theorem universallyClosed_iff_universallyTopologically (f : X ⟶ Y) :
    UniversallyClosed f ↔ universallyTopologically @IsClosedMap f :=
  Iff.rfl

/-- **Unfolding lemma for `TauCeti.AdicSpace.UniversallyClosed`**: `f` is universally closed
exactly when it is locally of weakly finite type and, in every pullback square
`IsPullback p q f g` with `g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the base change
`q : X' ⟶ Y'` has closed underlying map. -/
theorem universallyClosed_iff_forall_isPullback (f : X ⟶ Y) :
    UniversallyClosed f ↔ LocallyOfWeaklyFiniteType f ∧
      ∀ ⦃X' Y' : AdicSpace.{u}⦄ (p : X' ⟶ X) (q : X' ⟶ Y') (g : Y' ⟶ Y),
        IsPullback p q f g → IsAdic g → Y'.IsLocallyStablySheafy → IsClosedMap q.hom.base :=
  universallyTopologically_iff_forall_isPullback f

/-- A universally closed morphism is locally of weakly finite type. -/
theorem UniversallyClosed.locallyOfWeaklyFiniteType {f : X ⟶ Y} (hf : UniversallyClosed f) :
    LocallyOfWeaklyFiniteType f :=
  universallyTopologically.locallyOfWeaklyFiniteType hf

/-- A universally closed morphism is adic. -/
theorem UniversallyClosed.isAdic {f : X ⟶ Y} (hf : UniversallyClosed f) : IsAdic f :=
  universallyTopologically.isAdic hf

/-- **Base changes of a universally closed morphism are closed maps**: in a pullback square
`IsPullback p q f g` with `g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the base change
`q : X' ⟶ Y'` of a universally closed `f` has closed underlying map. -/
theorem UniversallyClosed.isClosedMap_of_isPullback {X' Y' : AdicSpace.{u}} {p : X' ⟶ X}
    {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (hf : UniversallyClosed f) (hs : IsPullback p q f g)
    (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) : IsClosedMap q.hom.base :=
  universallyTopologically.hom_base_of_isPullback hf hs hg hY'

/-- **The base changes tested by universal closedness exist**: the fibre product of a universally
closed `f` with an adic morphism `g : Y' ⟶ Y` from a locally stably sheafy space exists in
`AdicSpace` (Huber 1996, Proposition 1.2.2(b)). -/
theorem UniversallyClosed.hasPullback {Y' : AdicSpace.{u}} {f : X ⟶ Y} (hf : UniversallyClosed f)
    {g : Y' ⟶ Y} (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) : HasPullback f g :=
  universallyTopologically.hasPullback hf hg hY'

/-- The second projection `pullback.snd f g : X ×_Y Y' ⟶ Y'` of a universally closed `f` along
an adic morphism `g` from a locally stably sheafy space is a closed map. -/
theorem UniversallyClosed.isClosedMap_pullback_snd {Y' : AdicSpace.{u}} {f : X ⟶ Y}
    {g : Y' ⟶ Y} [HasPullback f g] (hf : UniversallyClosed f) (hg : IsAdic g)
    (hY' : Y'.IsLocallyStablySheafy) : IsClosedMap (pullback.snd f g).hom.base :=
  universallyTopologically.pullback_snd_hom_base hf hg hY'

/-- In a pullback square `IsPullback p q f g`, the base change `q` is a closed map exactly when
the second projection of the chosen fibre product `pullback f g` is. -/
theorem isClosedMap_iff_isClosedMap_pullback_snd {X' Y' : AdicSpace.{u}} {p : X' ⟶ X}
    {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} [HasPullback f g] (hs : IsPullback p q f g) :
    IsClosedMap q.hom.base ↔ IsClosedMap (pullback.snd f g).hom.base :=
  hom_base_iff_pullback_snd_hom_base_of_isPullback (fun he h ↦ h.comp he.isClosedMap) hs

/-- **Universal closedness on the chosen fibre products**: `f` is universally closed exactly when
it is locally of weakly finite type and, for every adic morphism `g : Y' ⟶ Y` from a locally stably
sheafy space, the second projection `pullback.snd f g` is a closed map. The fibre product exists
by `TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_left`. -/
theorem universallyClosed_iff (f : X ⟶ Y) :
    UniversallyClosed f ↔ LocallyOfWeaklyFiniteType f ∧
      ∀ ⦃Y' : AdicSpace.{u}⦄ (g : Y' ⟶ Y) [HasPullback f g], IsAdic g →
        Y'.IsLocallyStablySheafy → IsClosedMap (pullback.snd f g).hom.base :=
  universallyTopologically_iff (fun he h ↦ h.comp he.isClosedMap) f

/-- **A universally closed morphism is closed** (Huber 1996, Definition 1.3.2(i)): if
`f : X ⟶ Y` is universally closed and `Y` is locally stably sheafy, then the underlying map of `f`
is closed. -/
theorem UniversallyClosed.isClosedMap {f : X ⟶ Y} (hf : UniversallyClosed f)
    (hY : Y.IsLocallyStablySheafy) : IsClosedMap f.hom.base :=
  universallyTopologically.hom_base hf hY

/-- **Base-change stability of universal closedness** (Huber 1996, §1.3): in a pullback square
`IsPullback p q f g` with `f` universally closed, `g : Y' ⟶ Y` adic and `Y'` locally stably
sheafy, the base change `q : X' ⟶ Y'` is universally closed. -/
theorem UniversallyClosed.of_isPullback {X' Y' : AdicSpace.{u}} {p : X' ⟶ X} {q : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (hf : UniversallyClosed f) (hs : IsPullback p q f g)
    (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) : UniversallyClosed q :=
  universallyTopologically.of_isPullback hf hs hg hY'

/-- **Isomorphisms are universally closed**: every isomorphism `f : X ⟶ Y` of adic spaces is
universally closed. -/
theorem UniversallyClosed.of_isIso (f : X ⟶ Y) [IsIso f] : UniversallyClosed f :=
  universallyTopologically.of_isIso IsHomeomorph.isClosedMap f

/-- **Morphisms out of the empty adic space are universally closed**: if the underlying space of
`X` is empty, every morphism `f : X ⟶ Y` of adic spaces is universally closed. -/
theorem UniversallyClosed.of_isEmpty (f : X ⟶ Y) [IsEmpty X.obj] : UniversallyClosed f := by
  -- every base change of `f` again has empty source
  refine (universallyClosed_iff_forall_isPullback f).mpr
    ⟨(IsWeaklyFiniteType.of_isEmpty f).locallyOfWeaklyFiniteType, fun X' _ p q _ _ _ _ s _ ↦ ?_⟩
  have : IsEmpty X'.obj := Function.isEmpty p.hom.base
  rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
  exact isClosed_empty

/-- **Composition of universally closed morphisms** (Huber 1996, §1.3): if `f : X ⟶ Y` and
`g : Y ⟶ Z` are universally closed, then so is `f ≫ g`. -/
theorem UniversallyClosed.comp {Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : UniversallyClosed f) (hg : UniversallyClosed g) : UniversallyClosed (f ≫ g) :=
  universallyTopologically.comp (fun hf hg ↦ hg.comp hf) hf hg

/-- **Universal closedness descends along surjections**: let `f : X ⟶ Y` be surjective on points
and `g : Y ⟶ Z` locally of weakly finite type. If `f ≫ g` is universally closed, then so is `g`.
This is the analogue for adic spaces of [Stacks, Tag 03GN]. -/
theorem UniversallyClosed.of_comp_of_surjective {Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : UniversallyClosed (f ≫ g)) (hg : LocallyOfWeaklyFiniteType g)
    (hf : Function.Surjective f.hom.base) : UniversallyClosed g := by
  refine (universallyClosed_iff_forall_isPullback g).mpr ⟨hg, fun Y' Z' p q h hs hh hZ' ↦ ?_⟩
  have hf' : LocallyOfWeaklyFiniteType f := .of_comp hfg.locallyOfWeaklyFiniteType
  have hY' : Y'.IsLocallyStablySheafy :=
    hZ'.of_locallyOfWeaklyFiniteType (hg.of_isPullback hs hh hZ')
  have hp : IsAdic p := .of_isPullback_of_locallyOfWeaklyFiniteType hs hg hh hZ'
  have := hasPullback_of_locallyOfWeaklyFiniteType_left hf' hp hY'
  -- the base change of `f ≫ g` along `h` is the base change of `f` along `p`, followed by `q`
  have hsq := IsPullback.of_hasPullback f p
  have hclosed := hfg.isClosedMap_of_isPullback (hsq.paste_vert hs) hh hZ'
  rw [ObjectProperty.FullSubcategory.comp_hom] at hclosed
  exact .of_comp_surjective (surjective_hom_base_of_isPullback hsq hf' hp hY' hf)
    (pullback.snd f p).hom.base.hom.continuous hclosed

/-- Universal closedness is stable under composition. -/
instance UniversallyClosed.isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition UniversallyClosed.{u} where
  comp_mem _ _ hf hg := hf.comp hg

/-- **Identities are universally closed.** -/
instance UniversallyClosed.containsIdentities :
    MorphismProperty.ContainsIdentities UniversallyClosed.{u} where
  id_mem X := of_isIso (𝟙 X)

/-- Universal closedness is multiplicative: it contains identities and is stable under
composition. -/
instance UniversallyClosed.isMultiplicative :
    MorphismProperty.IsMultiplicative UniversallyClosed.{u} where

/-- Universal closedness is invariant under isomorphisms of the source and of the target. -/
instance UniversallyClosed.respectsIso : MorphismProperty.RespectsIso UniversallyClosed.{u} :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f _ ↦ of_isIso f

end TauCeti.AdicSpace
