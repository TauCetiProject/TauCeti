/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.WeaklyFiniteType

/-!
# Universally topological properties of morphisms of adic spaces

Fibre products of adic spaces need not exist, so Huber's universal properties of morphisms
(Huber 1996, Definition 1.3.2(i)) only test the base changes that are known to exist. Given a
property `P` of continuous maps, a morphism `f : X ⟶ Y` of adic spaces satisfies
`TauCeti.AdicSpace.universallyTopologically P` if it is locally of weakly finite type and, for
every adic morphism `g : Y' ⟶ Y` from a locally stably sheafy adic space `Y'` and every pullback
square of `f` along `g` in `AdicSpace`, the base change `X' ⟶ Y'` of `f` has underlying map
satisfying `P`. These are the base changes along which Huber's fibre product exists
(`TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_left`); following Wedhorn
(Definition 8.54), the test spaces are the locally stably sheafy ones, which Huber's standing
hypothesis (1.1.1) makes automatic.

This is the adic counterpart of Mathlib's `MorphismProperty.universally` applied to
`AlgebraicGeometry.topologically P` for schemes. Universally closed morphisms
(`TauCeti.AdicSpace.UniversallyClosed`) and universal homeomorphisms
(`TauCeti.AdicSpace.IsUniversalHomeomorphism`) are its instances for closed maps and for
homeomorphisms, and the general results below give both their basic theory.

## Main definitions

* `TauCeti.AdicSpace.universallyTopologically`: the morphisms of adic spaces whose tested base
  changes all have underlying map satisfying a given property of continuous maps.

## Main results

* `TauCeti.AdicSpace.universallyTopologically_iff_forall_isPullback`: the defining condition, on
  all pullback squares.
* `TauCeti.AdicSpace.universallyTopologically_iff`: if `P` is invariant under precomposition with
  homeomorphisms, the defining condition can be read on the chosen fibre products `pullback f g`.
* `TauCeti.AdicSpace.universallyTopologically.hom_base_of_isPullback`,
  `TauCeti.AdicSpace.universallyTopologically.hasPullback`,
  `TauCeti.AdicSpace.universallyTopologically.hom_base`: the tested base changes exist and satisfy
  `P`, and so does the morphism itself when its target is locally stably sheafy.
* `TauCeti.AdicSpace.universallyTopologically.of_isPullback`: stability under base change along
  adic morphisms from locally stably sheafy spaces.
* `TauCeti.AdicSpace.universallyTopologically.mono`,
  `TauCeti.AdicSpace.universallyTopologically_and_iff`: `universallyTopologically P` is monotone in
  `P` and turns conjunctions of properties into conjunctions.
* `TauCeti.AdicSpace.universallyTopologically.of_isIso`,
  `TauCeti.AdicSpace.universallyTopologically.comp`: if `P` holds for homeomorphisms, isomorphisms
  qualify, and if `P` is stable under composition, so is `universallyTopologically P`.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.3, Definition 1.3.2.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.6, Definition 8.54.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AdicSpace

universe u

variable (P : ∀ {α β : Type u} [TopologicalSpace α] [TopologicalSpace β], (α → β) → Prop)
  {X Y : AdicSpace.{u}}

/-- **Universally topological properties of morphisms of adic spaces** (after Huber 1996,
Definition 1.3.2(i)): for a property `P` of continuous maps, `f : X ⟶ Y` satisfies
`universallyTopologically P` if it is locally of weakly finite type and, for every adic morphism
`g : Y' ⟶ Y` from a locally stably sheafy adic space `Y'` and every pullback square
`IsPullback p q f g`, the underlying map of the base change `q : X' ⟶ Y'` of `f` satisfies `P`. -/
def universallyTopologically : MorphismProperty AdicSpace.{u} := fun X Y f ↦
  LocallyOfWeaklyFiniteType f ∧
    ∀ ⦃X' Y' : AdicSpace.{u}⦄ (p : X' ⟶ X) (q : X' ⟶ Y') (g : Y' ⟶ Y),
      IsPullback p q f g → IsAdic g → Y'.IsLocallyStablySheafy → P q.hom.base

variable {P}

/-- **Unfolding lemma for `TauCeti.AdicSpace.universallyTopologically`**: `f` satisfies
`universallyTopologically P` exactly when it is locally of weakly finite type and, in every pullback
square `IsPullback p q f g` with `g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the underlying
map of the base change `q : X' ⟶ Y'` satisfies `P`. -/
theorem universallyTopologically_iff_forall_isPullback (f : X ⟶ Y) :
    universallyTopologically P f ↔ LocallyOfWeaklyFiniteType f ∧
      ∀ ⦃X' Y' : AdicSpace.{u}⦄ (p : X' ⟶ X) (q : X' ⟶ Y') (g : Y' ⟶ Y),
        IsPullback p q f g → IsAdic g → Y'.IsLocallyStablySheafy → P q.hom.base :=
  Iff.rfl

/-- A morphism satisfying `universallyTopologically P` is locally of weakly finite type. -/
theorem universallyTopologically.locallyOfWeaklyFiniteType {f : X ⟶ Y}
    (hf : universallyTopologically P f) : LocallyOfWeaklyFiniteType f :=
  hf.1

/-- A morphism satisfying `universallyTopologically P` is adic. -/
theorem universallyTopologically.isAdic {f : X ⟶ Y} (hf : universallyTopologically P f) :
    IsAdic f :=
  hf.1.isAdic

/-- **The tested base changes satisfy `P`**: in a pullback square `IsPullback p q f g` with
`g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the underlying map of the base change
`q : X' ⟶ Y'` of `f` satisfies `P` when `f` satisfies `universallyTopologically P`. -/
theorem universallyTopologically.hom_base_of_isPullback {X' Y' : AdicSpace.{u}} {p : X' ⟶ X}
    {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (hf : universallyTopologically P f)
    (hs : IsPullback p q f g) (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) :
    P q.hom.base :=
  hf.2 p q g hs hg hY'

/-- **The tested base changes exist**: the fibre product of a morphism `f` satisfying
`universallyTopologically P` with an adic morphism `g : Y' ⟶ Y` from a locally stably sheafy space
exists in `AdicSpace` (Huber 1996, Proposition 1.2.2(b)). -/
theorem universallyTopologically.hasPullback {Y' : AdicSpace.{u}} {f : X ⟶ Y}
    (hf : universallyTopologically P f) {g : Y' ⟶ Y} (hg : IsAdic g)
    (hY' : Y'.IsLocallyStablySheafy) : HasPullback f g :=
  hasPullback_of_locallyOfWeaklyFiniteType_left hf.1 hg hY'

/-- The underlying map of the second projection `pullback.snd f g : X ×_Y Y' ⟶ Y'` of a morphism
`f` satisfying `universallyTopologically P`, along an adic morphism `g` from a locally stably
sheafy space, satisfies `P`. -/
theorem universallyTopologically.pullback_snd_hom_base {Y' : AdicSpace.{u}} {f : X ⟶ Y}
    {g : Y' ⟶ Y} [HasPullback f g] (hf : universallyTopologically P f) (hg : IsAdic g)
    (hY' : Y'.IsLocallyStablySheafy) : P (pullback.snd f g).hom.base :=
  hf.hom_base_of_isPullback (.of_hasPullback f g) hg hY'

/-- If `P` is invariant under precomposition with homeomorphisms, then in a pullback square
`IsPullback p q f g` the underlying map of the base change `q` satisfies `P` exactly when that of
the second projection of the chosen fibre product `pullback f g` does. -/
theorem hom_base_iff_pullback_snd_hom_base_of_isPullback
    (hP : ∀ {α β γ : Type u} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
      {e : α → β} {h : β → γ}, IsHomeomorph e → P h → P (h ∘ e))
    {X' Y' : AdicSpace.{u}} {p : X' ⟶ X} {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    [HasPullback f g] (hs : IsPullback p q f g) :
    P q.hom.base ↔ P (pullback.snd f g).hom.base := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← hs.isoPullback_inv_snd, comp_hom_base]
    exact hP (isHomeomorph_hom_base_of_isIso _) h
  · rw [← hs.isoPullback_hom_snd, comp_hom_base]
    exact hP (isHomeomorph_hom_base_of_isIso _) h

/-- **`universallyTopologically P` on the chosen fibre products**: if `P` is invariant under
precomposition with homeomorphisms, then `f` satisfies `universallyTopologically P` exactly when it
is locally of weakly finite type and, for every adic morphism `g : Y' ⟶ Y` from a locally stably
sheafy space, the underlying map of the second projection `pullback.snd f g` satisfies `P`. The
fibre product exists by `TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_left`. -/
theorem universallyTopologically_iff
    (hP : ∀ {α β γ : Type u} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
      {e : α → β} {h : β → γ}, IsHomeomorph e → P h → P (h ∘ e))
    (f : X ⟶ Y) :
    universallyTopologically P f ↔ LocallyOfWeaklyFiniteType f ∧
      ∀ ⦃Y' : AdicSpace.{u}⦄ (g : Y' ⟶ Y) [HasPullback f g], IsAdic g →
        Y'.IsLocallyStablySheafy → P (pullback.snd f g).hom.base := by
  refine ⟨fun hf ↦ ⟨hf.1, fun _ g _ hg hY' ↦ hf.pullback_snd_hom_base hg hY'⟩,
    fun ⟨hf, h⟩ ↦ ⟨hf, fun X' Y' p q g hs hg hY' ↦ ?_⟩⟩
  have := hs.hasPullback
  exact (hom_base_iff_pullback_snd_hom_base_of_isPullback hP hs).mpr (h g hg hY')

/-- **The morphism itself satisfies `P`**: if `f : X ⟶ Y` satisfies `universallyTopologically P`
and `Y` is locally stably sheafy, then the underlying map of `f` satisfies `P`. -/
theorem universallyTopologically.hom_base {f : X ⟶ Y} (hf : universallyTopologically P f)
    (hY : Y.IsLocallyStablySheafy) : P f.hom.base :=
  -- `f` is its own base change along the identity of `Y`
  hf.hom_base_of_isPullback .of_id_fst (MorphismProperty.id_mem _ Y) hY

/-- **Base-change stability** (Huber 1996, §1.3): in a pullback square `IsPullback p q f g` with
`f` satisfying `universallyTopologically P`, `g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the
base change `q : X' ⟶ Y'` satisfies `universallyTopologically P`. -/
theorem universallyTopologically.of_isPullback {X' Y' : AdicSpace.{u}} {p : X' ⟶ X}
    {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (hf : universallyTopologically P f)
    (hs : IsPullback p q f g) (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) :
    universallyTopologically P q :=
  -- a base change of `q` along an adic `h : Y'' ⟶ Y'` is the base change of `f` along `h ≫ g`
  ⟨hf.1.of_isPullback hs hg hY', fun _ _ _ _ _ hs' hh hY'' ↦
    hf.hom_base_of_isPullback (hs'.paste_horiz hs)
      (MorphismProperty.comp_mem _ _ _ hh hg) hY''⟩

/-- **Monotonicity in `P`** (the adic counterpart of Mathlib's `MorphismProperty.universally_mono`):
if every continuous map satisfying `P` satisfies `Q`, then every morphism satisfying
`universallyTopologically P` satisfies `universallyTopologically Q`. Only continuous maps need to
be considered, since the underlying maps of morphisms of adic spaces are continuous. -/
theorem universallyTopologically.mono
    {Q : ∀ {α β : Type u} [TopologicalSpace α] [TopologicalSpace β], (α → β) → Prop}
    (h : ∀ {α β : Type u} [TopologicalSpace α] [TopologicalSpace β] {e : α → β},
      Continuous e → P e → Q e)
    {f : X ⟶ Y} (hf : universallyTopologically P f) : universallyTopologically Q f :=
  ⟨hf.1, fun _ _ _ q _ hs hg hY' ↦
    h q.hom.base.hom.continuous (hf.hom_base_of_isPullback hs hg hY')⟩

/-- **Conjunctions** (the adic counterpart of Mathlib's `MorphismProperty.universally_inf`): `f`
satisfies `universallyTopologically` for the conjunction of `P` and `Q` exactly when it satisfies
both `universallyTopologically P` and `universallyTopologically Q`. -/
theorem universallyTopologically_and_iff
    {Q : ∀ {α β : Type u} [TopologicalSpace α] [TopologicalSpace β], (α → β) → Prop}
    (f : X ⟶ Y) :
    universallyTopologically (fun e ↦ P e ∧ Q e) f ↔
      universallyTopologically P f ∧ universallyTopologically Q f :=
  ⟨fun hf ↦ ⟨hf.mono fun _ h ↦ h.1, hf.mono fun _ h ↦ h.2⟩, fun ⟨hP, hQ⟩ ↦
    ⟨hP.1, fun _ _ _ _ _ hs hg hY' ↦
      ⟨hP.hom_base_of_isPullback hs hg hY', hQ.hom_base_of_isPullback hs hg hY'⟩⟩⟩

/-- **Isomorphisms qualify**: if `P` holds for homeomorphisms, every isomorphism `f : X ⟶ Y` of
adic spaces satisfies `universallyTopologically P`. -/
theorem universallyTopologically.of_isIso
    (hP : ∀ {α β : Type u} [TopologicalSpace α] [TopologicalSpace β] {e : α → β},
      IsHomeomorph e → P e)
    (f : X ⟶ Y) [IsIso f] : universallyTopologically P f :=
  -- every base change of an isomorphism is an isomorphism, hence a homeomorphism
  ⟨MorphismProperty.of_isIso _ f, fun _ _ _ q _ hs _ _ ↦
    have := hs.isIso_snd_of_isIso
    hP (isHomeomorph_hom_base_of_isIso q)⟩

/-- **Composition** (Huber 1996, §1.3): if `P` is stable under composition and `f : X ⟶ Y` and
`g : Y ⟶ Z` satisfy `universallyTopologically P`, then so does `f ≫ g`. -/
theorem universallyTopologically.comp
    (hP : ∀ {α β γ : Type u} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
      {e : α → β} {h : β → γ}, P e → P h → P (h ∘ e))
    {Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : universallyTopologically P f)
    (hg : universallyTopologically P g) : universallyTopologically P (f ≫ g) := by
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
  exact hP (hf.hom_base_of_isPullback hl
    (IsAdic.pullback_fst_of_locallyOfWeaklyFiniteType hg.1 hh hZ')
    (isLocallyStablySheafy_pullback_of_locallyOfWeaklyFiniteType_left hg.1 hh hZ'))
    (hg.pullback_snd_hom_base hh hZ')

/-- If a property of continuous maps descends along continuous surjections, its universal
version descends along morphisms surjective on points. The second factor must be locally of
weakly finite type so that its adic base changes exist. -/
theorem universallyTopologically.of_comp_of_surjective
    (hP : ∀ {α β γ : Type u} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
      {e : α → β} {h : β → γ}, Function.Surjective e → Continuous e → P (h ∘ e) → P h)
    {Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hfg : universallyTopologically P (f ≫ g)) (hg : LocallyOfWeaklyFiniteType g)
    (hf : Function.Surjective f.hom.base) : universallyTopologically P g := by
  refine ⟨hg, fun Y' Z' p q h hs hh hZ' ↦ ?_⟩
  have hf' : LocallyOfWeaklyFiniteType f := .of_comp hfg.locallyOfWeaklyFiniteType
  have hY' : Y'.IsLocallyStablySheafy :=
    hZ'.of_locallyOfWeaklyFiniteType (hg.of_isPullback hs hh hZ')
  have hp : IsAdic p := .of_isPullback_of_locallyOfWeaklyFiniteType hs hg hh hZ'
  have := hasPullback_of_locallyOfWeaklyFiniteType_left hf' hp hY'
  -- the base change of `f ≫ g` along `h` is the base change of `f` along `p`, followed by `q`
  have hsq := IsPullback.of_hasPullback f p
  have hcomp := hfg.hom_base_of_isPullback (hsq.paste_vert hs) hh hZ'
  rw [ObjectProperty.FullSubcategory.comp_hom] at hcomp
  exact hP (surjective_hom_base_of_isPullback hsq hf' hp hY' hf)
    (pullback.snd f p).hom.base.hom.continuous hcomp

end TauCeti.AdicSpace
