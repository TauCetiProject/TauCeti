/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType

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
standing hypothesis (1.1.1) makes automatic.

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
`IsPullback p q f g`, the base change `q : X' ⟶ Y'` of `f` has closed underlying map.

The type is `MorphismProperty AdicSpace` written out, so that `UniversallyClosed` is visibly
proposition-valued and its namespace hosts the dot-notation API below. -/
def UniversallyClosed : ∀ ⦃X Y : AdicSpace.{u}⦄, (X ⟶ Y) → Prop := fun X Y f ↦
  LocallyOfWeaklyFiniteType f ∧
    ∀ ⦃X' Y' : AdicSpace.{u}⦄ (p : X' ⟶ X) (q : X' ⟶ Y') (g : Y' ⟶ Y),
      IsPullback p q f g → IsAdic g → Y'.IsLocallyStablySheafy → IsClosedMap q.hom.base

/-- **Unfolding lemma for `TauCeti.AdicSpace.UniversallyClosed`**: `f` is universally closed
exactly when it is locally of weakly finite type and, in every pullback square
`IsPullback p q f g` with `g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the base change
`q : X' ⟶ Y'` has closed underlying map. -/
theorem universallyClosed_iff_forall_isPullback (f : X ⟶ Y) :
    UniversallyClosed f ↔ LocallyOfWeaklyFiniteType f ∧
      ∀ ⦃X' Y' : AdicSpace.{u}⦄ (p : X' ⟶ X) (q : X' ⟶ Y') (g : Y' ⟶ Y),
        IsPullback p q f g → IsAdic g → Y'.IsLocallyStablySheafy → IsClosedMap q.hom.base :=
  Iff.rfl

/-- A universally closed morphism is locally of weakly finite type. -/
theorem UniversallyClosed.locallyOfWeaklyFiniteType {f : X ⟶ Y} (hf : UniversallyClosed f) :
    LocallyOfWeaklyFiniteType f :=
  hf.1

/-- A universally closed morphism is adic. -/
theorem UniversallyClosed.isAdic {f : X ⟶ Y} (hf : UniversallyClosed f) : IsAdic f :=
  hf.1.isAdic

/-- **Base changes of a universally closed morphism are closed maps**: in a pullback square
`IsPullback p q f g` with `g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the base change
`q : X' ⟶ Y'` of a universally closed `f` has closed underlying map. -/
theorem UniversallyClosed.isClosedMap_of_isPullback {X' Y' : AdicSpace.{u}} {p : X' ⟶ X}
    {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (hf : UniversallyClosed f) (hs : IsPullback p q f g)
    (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) : IsClosedMap q.hom.base :=
  hf.2 p q g hs hg hY'

/-- **The base changes tested by universal closedness exist**: the fibre product of a universally
closed `f` with an adic morphism `g : Y' ⟶ Y` from a locally stably sheafy space exists in
`AdicSpace` (Huber 1996, Proposition 1.2.2(b)). -/
theorem UniversallyClosed.hasPullback {Y' : AdicSpace.{u}} {f : X ⟶ Y} (hf : UniversallyClosed f)
    {g : Y' ⟶ Y} (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) : HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_left hf.1 hg hY'

/-- The second projection `pullback.snd f g : X ×_Y Y' ⟶ Y'` of a universally closed `f` along
an adic morphism `g` from a locally stably sheafy space is a closed map. -/
theorem UniversallyClosed.isClosedMap_pullback_snd {Y' : AdicSpace.{u}} {f : X ⟶ Y}
    {g : Y' ⟶ Y} [HasPullback f g] (hf : UniversallyClosed f) (hg : IsAdic g)
    (hY' : Y'.IsLocallyStablySheafy) : IsClosedMap (pullback.snd f g).hom.base :=
  hf.isClosedMap_of_isPullback (.of_hasPullback f g) hg hY'

/-- In a pullback square `IsPullback p q f g`, the base change `q` is a closed map exactly when
the second projection of the chosen fibre product `pullback f g` is. -/
theorem isClosedMap_iff_isClosedMap_pullback_snd {X' Y' : AdicSpace.{u}} {p : X' ⟶ X}
    {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} [HasPullback f g] (hs : IsPullback p q f g) :
    IsClosedMap q.hom.base ↔ IsClosedMap (pullback.snd f g).hom.base := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← hs.isoPullback_inv_snd, comp_hom_base]
    exact h.comp (isHomeomorph_hom_base_of_isIso _).isClosedMap
  · rw [← hs.isoPullback_hom_snd, comp_hom_base]
    exact h.comp (isHomeomorph_hom_base_of_isIso _).isClosedMap

/-- **Universal closedness on the chosen fibre products**: `f` is universally closed exactly when
it is locally of weakly finite type and, for every adic morphism `g : Y' ⟶ Y` from a locally stably
sheafy space, the second projection `pullback.snd f g` is a closed map. The fibre product exists
by `TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_left`. -/
theorem universallyClosed_iff (f : X ⟶ Y) :
    UniversallyClosed f ↔ LocallyOfWeaklyFiniteType f ∧
      ∀ ⦃Y' : AdicSpace.{u}⦄ (g : Y' ⟶ Y) [HasPullback f g], IsAdic g →
        Y'.IsLocallyStablySheafy → IsClosedMap (pullback.snd f g).hom.base := by
  refine ⟨fun hf ↦ ⟨hf.1, fun _ g _ hg hY' ↦ hf.isClosedMap_pullback_snd hg hY'⟩,
    fun ⟨hf, h⟩ ↦ ⟨hf, fun X' Y' p q g hs hg hY' ↦ ?_⟩⟩
  have := hs.hasPullback
  exact (isClosedMap_iff_isClosedMap_pullback_snd hs).mpr (h g hg hY')

/-- **A universally closed morphism is closed** (Huber 1996, Definition 1.3.2(i)): if
`f : X ⟶ Y` is universally closed and `Y` is locally stably sheafy, then the underlying map of `f`
is closed. -/
theorem UniversallyClosed.isClosedMap {f : X ⟶ Y} (hf : UniversallyClosed f)
    (hY : Y.IsLocallyStablySheafy) : IsClosedMap f.hom.base :=
  -- `f` is its own base change along the identity of `Y`
  hf.isClosedMap_of_isPullback .of_id_fst (MorphismProperty.id_mem _ Y) hY

/-- **Base-change stability of universal closedness** (Huber 1996, §1.3): in a pullback square
`IsPullback p q f g` with `f` universally closed, `g : Y' ⟶ Y` adic and `Y'` locally stably
sheafy, the base change `q : X' ⟶ Y'` is universally closed. -/
theorem UniversallyClosed.of_isPullback {X' Y' : AdicSpace.{u}} {p : X' ⟶ X} {q : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (hf : UniversallyClosed f) (hs : IsPullback p q f g)
    (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) : UniversallyClosed q :=
  -- a base change of `q` along an adic `h : Y'' ⟶ Y'` is the base change of `f` along `h ≫ g`
  ⟨hf.1.of_isPullback hs hg hY', fun _ _ _ _ _ hs' hh hY'' ↦
    hf.isClosedMap_of_isPullback (hs'.paste_horiz hs)
      (MorphismProperty.comp_mem _ _ _ hh hg) hY''⟩

/-- **Isomorphisms are universally closed**: every isomorphism `f : X ⟶ Y` of adic spaces is
universally closed. -/
theorem UniversallyClosed.of_isIso (f : X ⟶ Y) [IsIso f] : UniversallyClosed f :=
  -- every base change of an isomorphism is an isomorphism, hence a homeomorphism
  ⟨MorphismProperty.of_isIso _ f, fun _ _ _ q _ hs _ _ ↦
    have := hs.isIso_snd_of_isIso
    (isHomeomorph_hom_base_of_isIso q).isClosedMap⟩

/-- **Morphisms out of the empty adic space are universally closed**: if the underlying space of
`X` is empty, every morphism `f : X ⟶ Y` of adic spaces is universally closed. -/
theorem UniversallyClosed.of_isEmpty (f : X ⟶ Y) [IsEmpty X.obj] : UniversallyClosed f := by
  -- every base change of `f` again has empty source
  refine ⟨(IsWeaklyFiniteType.of_isEmpty f).locallyOfWeaklyFiniteType,
    fun X' _ p q _ _ _ _ s _ ↦ ?_⟩
  have : IsEmpty X'.obj := Function.isEmpty p.hom.base
  rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
  exact isClosed_empty

/-- **Composition of universally closed morphisms** (Huber 1996, §1.3): if `f : X ⟶ Y` and
`g : Y ⟶ Z` are universally closed, then so is `f ≫ g`. -/
theorem UniversallyClosed.comp {Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : UniversallyClosed f) (hg : UniversallyClosed g) : UniversallyClosed (f ≫ g) := by
  -- a base change of `f ≫ g` along an adic `h : Z' ⟶ Z` from a locally stably sheafy space is the
  -- base change of `f` along the adic projection `Y ×_Z Z' ⟶ Y`, whose source is again locally
  -- stably sheafy, followed by the base change `Y ×_Z Z' ⟶ Z'` of `g` along `h`
  refine ⟨hf.1.comp hg.1, fun X' Z' p q h hs hh hZ' ↦ ?_⟩
  have := hg.hasPullback hh hZ'
  -- `q` factors through the base change `pullback.snd g h` of `g`
  let l : X' ⟶ pullback g h := pullback.lift (p ≫ f) q (by rw [Category.assoc, hs.w])
  have hq : q = l ≫ pullback.snd g h := (pullback.lift_snd _ _ _).symm
  have hl : IsPullback p l f (pullback.fst g h) :=
    .of_bot (hq ▸ hs) (pullback.lift_fst _ _ _).symm (.of_hasPullback g h)
  rw [hq, comp_hom_base]
  exact (hg.isClosedMap_pullback_snd hh hZ').comp (hf.isClosedMap_of_isPullback hl
    (IsAdic.pullback_fst_of_locallyOfWeaklyFiniteType hg.1 hh hZ')
    (isLocallyStablySheafy_pullback_of_locallyOfWeaklyFiniteType_left hg.1 hh hZ'))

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
