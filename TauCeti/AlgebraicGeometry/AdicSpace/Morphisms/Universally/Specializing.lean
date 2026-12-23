/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Universally.Closed
public import TauCeti.Topology.Spectral.LocallyProConstructible

/-!
# Universally specializing morphisms of adic spaces

A morphism `f : X ⟶ Y` of adic spaces is *specializing at* a point `x` of `X`
(`TauCeti.AdicSpace.SpecializingAt`) if every specialization of `f(x)` in `Y` is the image of a
specialization of `x` in `X`. Being specializing at every point is Mathlib's `SpecializingMap` for
the underlying continuous map (`TauCeti.AdicSpace.specializingMap_iff_forall_specializingAt`).

Fibre products of adic spaces need not exist, so, exactly as for universal closedness
(`TauCeti.AdicSpace.UniversallyClosed`), Huber's universal specialization (Huber 1996,
Definition 1.3.3(i)) only tests the base changes that are known to exist: those along adic
morphisms `g : Y' ⟶ Y` from locally stably sheafy adic spaces `Y'`, following Wedhorn
(Definition 8.54). The morphism `f` is *universally specializing at* `x₀`
(`TauCeti.AdicSpace.UniversallySpecializingAt`) if, in every pullback square of `f` along such a
`g`, the base change `X' ⟶ Y'` is specializing at every point of `X'` over `x₀`; and `f` is
*universally specializing* (`TauCeti.AdicSpace.UniversallySpecializing`) if it is locally of
weakly finite type and every such base change is a specializing map. The latter is
`TauCeti.AdicSpace.universallyTopologically` for specializing maps, so its basic theory is the
general theory of that construction specialised to specializing maps. Universal specialization
at every point, together with local weak finite type, is universal specialization
(`TauCeti.AdicSpace.universallySpecializing_iff_forall_universallySpecializingAt`).

Closed maps are specializing, so universally closed morphisms are universally specializing
(`TauCeti.AdicSpace.UniversallyClosed.universallySpecializing`). Conversely, the underlying maps
of morphisms of adic spaces are maps of locally spectral spaces, and a quasi-compact adic morphism
is closed exactly when it is specializing
(`TauCeti.AdicSpace.QuasiCompact.isClosedMap_iff_specializingMap`), because the image of a closed
subset is then locally pro-constructible. Hence every quasi-compact base change of a universally
specializing morphism is a closed map
(`TauCeti.AdicSpace.UniversallySpecializing.isClosedMap_of_isPullback`). This is the topological
input of Huber's comparison of proper morphisms with quasi-compact partially proper ones (Huber
1996, Lemma 1.3.4). Universal specialization is the specialization-lifting clause of partial
properness (Huber 1996, Definition 1.3.3(ii)), and over analytic adic spaces it has a valuative
characterisation (Huber 1996, Proposition 1.3.8).

## Main definitions

* `TauCeti.AdicSpace.SpecializingAt`: a morphism of adic spaces specializing at a point.
* `TauCeti.AdicSpace.UniversallySpecializingAt`: a morphism of adic spaces universally
  specializing at a point.
* `TauCeti.AdicSpace.UniversallySpecializing`: universally specializing morphisms of adic spaces.

## Main results

* `TauCeti.AdicSpace.specializingMap_iff_forall_specializingAt`: a morphism is specializing at
  every point exactly when its underlying map is specializing.
* `TauCeti.AdicSpace.universallySpecializing_iff_forall_universallySpecializingAt`: universal
  specialization is local weak finite type together with universal specialization at every point.
* `TauCeti.AdicSpace.universallySpecializing_iff_forall_isPullback`,
  `TauCeti.AdicSpace.universallySpecializing_iff`: the defining condition, on all pullback
  squares and on the chosen fibre products `pullback f g`.
* `TauCeti.AdicSpace.UniversallySpecializing.specializingMap_of_isPullback`,
  `TauCeti.AdicSpace.UniversallySpecializing.specializingMap`: the tested base changes are
  specializing maps, and so is the morphism itself when its target is locally stably sheafy.
* `TauCeti.AdicSpace.UniversallySpecializing.of_isPullback`,
  `TauCeti.AdicSpace.UniversallySpecializingAt.of_isPullback`: stability under base change along
  adic morphisms from locally stably sheafy spaces.
* `TauCeti.AdicSpace.UniversallySpecializing.comp`, `TauCeti.AdicSpace.SpecializingAt.comp`,
  `TauCeti.AdicSpace.UniversallySpecializing.isMultiplicative`: stability under composition.
* `TauCeti.AdicSpace.UniversallyClosed.universallySpecializing`: universally closed morphisms are
  universally specializing.
* `TauCeti.AdicSpace.QuasiCompact.isClosedMap_iff_specializingMap`,
  `TauCeti.AdicSpace.UniversallySpecializing.isClosedMap_of_isPullback`,
  `TauCeti.AdicSpace.UniversallySpecializing.isClosedMap`: quasi-compact base changes of a
  universally specializing morphism are closed maps.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.3, Definition 1.3.3 and Lemma 1.3.4.
* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), §8.6, Definition 8.54.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AdicSpace

universe u

variable {X Y Z : AdicSpace.{u}}

/-! ### Specializing at a point -/

/-- A morphism `f : X ⟶ Y` of adic spaces is *specializing at* `x : X` if every specialization
`y` of `f(x)` in `Y` is the image `f(x')` of a specialization `x'` of `x` in `X` (Huber 1996,
Definition 1.3.3(i)). -/
def SpecializingAt (f : X ⟶ Y) (x : X.obj) : Prop :=
  ∀ ⦃y : Y.obj⦄, f.hom.base x ⤳ y → ∃ x', x ⤳ x' ∧ f.hom.base x' = y

/-- `f` is specializing at `x` exactly when the closure of `{f(x)}` lies in the image of the
closure of `{x}`. -/
theorem specializingAt_iff_closure_singleton_subset (f : X ⟶ Y) (x : X.obj) :
    SpecializingAt f x ↔ closure {f.hom.base x} ⊆ f.hom.base '' closure {x} := by
  simp only [SpecializingAt, Set.subset_def, ← specializes_iff_mem_closure, Set.mem_image]

/-- **Specializing at every point is specializing**: the underlying map of `f` is a specializing
map exactly when `f` is specializing at every point of `X`. -/
theorem specializingMap_iff_forall_specializingAt (f : X ⟶ Y) :
    SpecializingMap f.hom.base ↔ ∀ x, SpecializingAt f x :=
  ⟨fun h _ _ hy ↦ h hy, fun h x _ hy ↦ h x hy⟩

/-- A morphism whose underlying map is specializing is specializing at every point. -/
theorem SpecializingAt.of_specializingMap {f : X ⟶ Y} (hf : SpecializingMap f.hom.base)
    (x : X.obj) : SpecializingAt f x :=
  (specializingMap_iff_forall_specializingAt f).mp hf x

/-- **Composition**: if `f : X ⟶ Y` is specializing at `x` and `g : Y ⟶ Z` is specializing at
`f(x)`, then `f ≫ g` is specializing at `x`. -/
theorem SpecializingAt.comp {f : X ⟶ Y} {g : Y ⟶ Z} {x : X.obj} (hf : SpecializingAt f x)
    (hg : SpecializingAt g (f.hom.base x)) : SpecializingAt (f ≫ g) x := by
  intro z hz
  simp only [comp_hom_base, Function.comp_apply] at hz ⊢
  obtain ⟨y, hxy, rfl⟩ := hg hz
  obtain ⟨x', hxx', rfl⟩ := hf hxy
  exact ⟨x', hxx', rfl⟩

/-! ### Universally specializing at a point -/

/-- A morphism `f : X ⟶ Y` of adic spaces is *universally specializing at* `x₀ : X` (Huber 1996,
Definition 1.3.3(i)) if, for every adic morphism `g : Y' ⟶ Y` from a locally stably sheafy adic
space `Y'`, every pullback square `IsPullback p q f g` and every point `x'` of `X'` with
`p(x') = x₀`, the base change `q : X' ⟶ Y'` of `f` is specializing at `x'`.

For `f` locally of weakly finite type these pullbacks exist
(`TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_left`), and universal specialization
at every point is then universal specialization
(`TauCeti.AdicSpace.universallySpecializing_iff_forall_universallySpecializingAt`). -/
def UniversallySpecializingAt (f : X ⟶ Y) (x₀ : X.obj) : Prop :=
  ∀ ⦃X' Y' : AdicSpace.{u}⦄ (p : X' ⟶ X) (q : X' ⟶ Y') (g : Y' ⟶ Y),
    IsPullback p q f g → IsAdic g → Y'.IsLocallyStablySheafy →
      ∀ x' : X'.obj, p.hom.base x' = x₀ → SpecializingAt q x'

/-- **The tested base changes are specializing over `x₀`**: if `f` is universally specializing at
`x₀`, then in a pullback square `IsPullback p q f g` with `g : Y' ⟶ Y` adic and `Y'` locally
stably sheafy, the base change `q` is specializing at every point over `x₀`. -/
theorem UniversallySpecializingAt.specializingAt_of_isPullback {X' Y' : AdicSpace.{u}}
    {p : X' ⟶ X} {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} {x₀ : X.obj}
    (hf : UniversallySpecializingAt f x₀) (hs : IsPullback p q f g) (hg : IsAdic g)
    (hY' : Y'.IsLocallyStablySheafy) {x' : X'.obj} (hx' : p.hom.base x' = x₀) :
    SpecializingAt q x' :=
  hf p q g hs hg hY' x' hx'

/-- **A morphism universally specializing at `x₀` is specializing at `x₀`** when its target is
locally stably sheafy: `f` is its own base change along the identity of `Y`. -/
theorem UniversallySpecializingAt.specializingAt {f : X ⟶ Y} {x₀ : X.obj}
    (hf : UniversallySpecializingAt f x₀) (hY : Y.IsLocallyStablySheafy) :
    SpecializingAt f x₀ :=
  hf.specializingAt_of_isPullback .of_id_fst (MorphismProperty.id_mem _ Y) hY rfl

/-- **Base-change stability at a point**: in a pullback square `IsPullback p q f g` with
`g : Y' ⟶ Y` adic, if `f` is universally specializing at `x₀`,
then the base change `q : X' ⟶ Y'` is universally specializing at every point `x'` over `x₀`. -/
theorem UniversallySpecializingAt.of_isPullback {X' Y' : AdicSpace.{u}} {p : X' ⟶ X}
    {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} {x₀ : X.obj}
    (hf : UniversallySpecializingAt f x₀) (hs : IsPullback p q f g) (hg : IsAdic g)
    {x' : X'.obj} (hx' : p.hom.base x' = x₀) :
    UniversallySpecializingAt q x' := by
  -- a base change of `q` along an adic `h : Y'' ⟶ Y'` is the base change of `f` along `h ≫ g`
  intro _ _ p' q' h hs' hh hY'' x'' hx''
  refine hf.specializingAt_of_isPullback (hs'.paste_horiz hs)
    (MorphismProperty.comp_mem _ _ _ hh hg) hY'' ?_
  rw [comp_hom_base, Function.comp_apply, hx'', hx']

/-! ### Universally specializing morphisms -/

/-- **Universally specializing morphisms of adic spaces** (Huber 1996, Definition 1.3.3(i)):
`f : X ⟶ Y` is *universally specializing* if it is locally of weakly finite type and, for every
adic morphism `g : Y' ⟶ Y` from a locally stably sheafy adic space `Y'` and every pullback square
`IsPullback p q f g`, the base change `q : X' ⟶ Y'` of `f` has specializing underlying map. This
is `TauCeti.AdicSpace.universallyTopologically` for specializing maps.

The type is `MorphismProperty AdicSpace` written out, so that `UniversallySpecializing` is visibly
proposition-valued and its namespace hosts the dot-notation API below. -/
def UniversallySpecializing : ∀ ⦃X Y : AdicSpace.{u}⦄, (X ⟶ Y) → Prop :=
  universallyTopologically @SpecializingMap

/-- `TauCeti.AdicSpace.UniversallySpecializing` is `TauCeti.AdicSpace.universallyTopologically`
for specializing maps, so the general results on `universallyTopologically` apply to it. -/
theorem universallySpecializing_iff_universallyTopologically (f : X ⟶ Y) :
    UniversallySpecializing f ↔ universallyTopologically @SpecializingMap f :=
  Iff.rfl

/-- **Unfolding lemma for `TauCeti.AdicSpace.UniversallySpecializing`**: `f` is universally
specializing exactly when it is locally of weakly finite type and, in every pullback square
`IsPullback p q f g` with `g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the base change
`q : X' ⟶ Y'` has specializing underlying map. -/
theorem universallySpecializing_iff_forall_isPullback (f : X ⟶ Y) :
    UniversallySpecializing f ↔ LocallyOfWeaklyFiniteType f ∧
      ∀ ⦃X' Y' : AdicSpace.{u}⦄ (p : X' ⟶ X) (q : X' ⟶ Y') (g : Y' ⟶ Y),
        IsPullback p q f g → IsAdic g → Y'.IsLocallyStablySheafy →
          SpecializingMap q.hom.base :=
  universallyTopologically_iff_forall_isPullback f

/-- **Universal specialization is pointwise** (Huber 1996, Definition 1.3.3(i)): `f` is
universally specializing exactly when it is locally of weakly finite type and universally
specializing at every point of `X`. -/
theorem universallySpecializing_iff_forall_universallySpecializingAt (f : X ⟶ Y) :
    UniversallySpecializing f ↔
      LocallyOfWeaklyFiniteType f ∧ ∀ x, UniversallySpecializingAt f x := by
  rw [universallySpecializing_iff_forall_isPullback]
  refine and_congr_right fun _ ↦ ⟨fun h x _ _ p q g hs hg hY' x' _ ↦
    .of_specializingMap (h p q g hs hg hY') x', fun h _ _ p q g hs hg hY' ↦ ?_⟩
  exact (specializingMap_iff_forall_specializingAt q).mpr fun x' ↦
    h (p.hom.base x') p q g hs hg hY' x' rfl

/-- A universally specializing morphism is universally specializing at every point. -/
theorem UniversallySpecializing.universallySpecializingAt {f : X ⟶ Y}
    (hf : UniversallySpecializing f) (x : X.obj) : UniversallySpecializingAt f x :=
  ((universallySpecializing_iff_forall_universallySpecializingAt f).mp hf).2 x

/-- A universally specializing morphism is locally of weakly finite type. -/
theorem UniversallySpecializing.locallyOfWeaklyFiniteType {f : X ⟶ Y}
    (hf : UniversallySpecializing f) : LocallyOfWeaklyFiniteType f :=
  universallyTopologically.locallyOfWeaklyFiniteType hf

/-- A universally specializing morphism is adic. -/
theorem UniversallySpecializing.isAdic {f : X ⟶ Y} (hf : UniversallySpecializing f) : IsAdic f :=
  universallyTopologically.isAdic hf

/-- **Base changes of a universally specializing morphism are specializing**: in a pullback
square `IsPullback p q f g` with `g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the base change
`q : X' ⟶ Y'` of a universally specializing `f` has specializing underlying map. -/
theorem UniversallySpecializing.specializingMap_of_isPullback {X' Y' : AdicSpace.{u}}
    {p : X' ⟶ X} {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (hf : UniversallySpecializing f)
    (hs : IsPullback p q f g) (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) :
    SpecializingMap q.hom.base :=
  universallyTopologically.hom_base_of_isPullback hf hs hg hY'

/-- **The base changes tested by universal specialization exist**: the fibre product of a
universally specializing `f` with an adic morphism `g : Y' ⟶ Y` from a locally stably sheafy space
exists in `AdicSpace` (Huber 1996, Proposition 1.2.2(b)). -/
theorem UniversallySpecializing.hasPullback {Y' : AdicSpace.{u}} {f : X ⟶ Y}
    (hf : UniversallySpecializing f) {g : Y' ⟶ Y} (hg : IsAdic g)
    (hY' : Y'.IsLocallyStablySheafy) : HasPullback f g :=
  universallyTopologically.hasPullback hf hg hY'

/-- The second projection `pullback.snd f g : X ×_Y Y' ⟶ Y'` of a universally specializing `f`
along an adic morphism `g` from a locally stably sheafy space has specializing underlying map. -/
theorem UniversallySpecializing.specializingMap_pullback_snd {Y' : AdicSpace.{u}} {f : X ⟶ Y}
    {g : Y' ⟶ Y} [HasPullback f g] (hf : UniversallySpecializing f) (hg : IsAdic g)
    (hY' : Y'.IsLocallyStablySheafy) : SpecializingMap (pullback.snd f g).hom.base :=
  universallyTopologically.pullback_snd_hom_base hf hg hY'

/-- In a pullback square `IsPullback p q f g`, the base change `q` has specializing underlying map
exactly when the second projection of the chosen fibre product `pullback f g` does. -/
theorem specializingMap_iff_specializingMap_pullback_snd {X' Y' : AdicSpace.{u}} {p : X' ⟶ X}
    {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} [HasPullback f g] (hs : IsPullback p q f g) :
    SpecializingMap q.hom.base ↔ SpecializingMap (pullback.snd f g).hom.base :=
  hom_base_iff_pullback_snd_hom_base_of_isPullback
    (fun he h ↦ by exact he.isClosedMap.specializingMap.comp h) hs

/-- **Universal specialization on the chosen fibre products**: `f` is universally specializing
exactly when it is locally of weakly finite type and, for every adic morphism `g : Y' ⟶ Y` from a
locally stably sheafy space, the second projection `pullback.snd f g` has specializing underlying
map. The fibre product exists by
`TauCeti.AdicSpace.hasPullback_of_locallyOfWeaklyFiniteType_left`. -/
theorem universallySpecializing_iff (f : X ⟶ Y) :
    UniversallySpecializing f ↔ LocallyOfWeaklyFiniteType f ∧
      ∀ ⦃Y' : AdicSpace.{u}⦄ (g : Y' ⟶ Y) [HasPullback f g], IsAdic g →
        Y'.IsLocallyStablySheafy → SpecializingMap (pullback.snd f g).hom.base :=
  universallyTopologically_iff (fun he h ↦ by exact he.isClosedMap.specializingMap.comp h) f

/-- **A universally specializing morphism is specializing**: if `f : X ⟶ Y` is universally
specializing and `Y` is locally stably sheafy, then the underlying map of `f` is specializing. -/
theorem UniversallySpecializing.specializingMap {f : X ⟶ Y} (hf : UniversallySpecializing f)
    (hY : Y.IsLocallyStablySheafy) : SpecializingMap f.hom.base :=
  universallyTopologically.hom_base hf hY

/-- **Base-change stability of universal specialization** (Huber 1996, §1.3): in a pullback
square `IsPullback p q f g` with `f` universally specializing, `g : Y' ⟶ Y` adic and `Y'` locally
stably sheafy, the base change `q : X' ⟶ Y'` is universally specializing. -/
theorem UniversallySpecializing.of_isPullback {X' Y' : AdicSpace.{u}} {p : X' ⟶ X}
    {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (hf : UniversallySpecializing f)
    (hs : IsPullback p q f g) (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) :
    UniversallySpecializing q :=
  universallyTopologically.of_isPullback hf hs hg hY'

/-- **Universally closed morphisms are universally specializing** (Huber 1996, §1.3): closed maps
are specializing. -/
theorem UniversallyClosed.universallySpecializing {f : X ⟶ Y} (hf : UniversallyClosed f) :
    UniversallySpecializing f :=
  universallyTopologically.mono (fun _ h ↦ h.specializingMap)
    ((universallyClosed_iff_universallyTopologically f).mp hf)

/-- **Isomorphisms are universally specializing**: every isomorphism `f : X ⟶ Y` of adic spaces
is universally specializing. -/
theorem UniversallySpecializing.of_isIso (f : X ⟶ Y) [IsIso f] : UniversallySpecializing f :=
  (UniversallyClosed.of_isIso f).universallySpecializing

/-- **Morphisms out of the empty adic space are universally specializing**: if the underlying
space of `X` is empty, every morphism `f : X ⟶ Y` of adic spaces is universally specializing. -/
theorem UniversallySpecializing.of_isEmpty (f : X ⟶ Y) [IsEmpty X.obj] :
    UniversallySpecializing f :=
  (UniversallyClosed.of_isEmpty f).universallySpecializing

/-- **Composition of universally specializing morphisms** (Huber 1996, §1.3): if `f : X ⟶ Y` and
`g : Y ⟶ Z` are universally specializing, then so is `f ≫ g`. -/
theorem UniversallySpecializing.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : UniversallySpecializing f)
    (hg : UniversallySpecializing g) : UniversallySpecializing (f ≫ g) :=
  universallyTopologically.comp (fun hf hg ↦ hf.comp hg) hf hg

/-- Universal specialization is stable under composition. -/
instance UniversallySpecializing.isStableUnderComposition :
    MorphismProperty.IsStableUnderComposition UniversallySpecializing.{u} where
  comp_mem _ _ hf hg := hf.comp hg

/-- **Identities are universally specializing.** -/
instance UniversallySpecializing.containsIdentities :
    MorphismProperty.ContainsIdentities UniversallySpecializing.{u} where
  id_mem X := of_isIso (𝟙 X)

/-- Universal specialization is multiplicative: it contains identities and is stable under
composition. -/
instance UniversallySpecializing.isMultiplicative :
    MorphismProperty.IsMultiplicative UniversallySpecializing.{u} where

/-- Universal specialization is invariant under isomorphisms of the source and of the target. -/
instance UniversallySpecializing.respectsIso :
    MorphismProperty.RespectsIso UniversallySpecializing.{u} :=
  MorphismProperty.respectsIso_of_isStableUnderComposition fun _ _ f _ ↦ of_isIso f

/-! ### Closedness of quasi-compact base changes -/

/-- **A quasi-compact adic morphism is closed exactly when it is specializing**: the underlying
map of a quasi-compact adic morphism `f : X ⟶ Y` of adic spaces is a closed map if and only if it
lifts specializations. This is the adic analogue of the corresponding statement for quasi-compact
morphisms of schemes (`AlgebraicGeometry.isClosedMap_iff_specializingMap`); the
underlying map is a quasi-compact locally spectral map between locally spectral spaces, so the
image of a closed subset is locally pro-constructible and hence closed as soon as it is stable
under specialization. -/
theorem QuasiCompact.isClosedMap_iff_specializingMap {f : X ⟶ Y} (hf : QuasiCompact f)
    (ha : IsAdic f) : IsClosedMap f.hom.base ↔ SpecializingMap f.hom.base :=
  ha.isLocallySpectralMap.isClosedMap_iff_specializingMap
    X.property.isLocallyAffinoid.isLocallySpectralSpace
    Y.property.isLocallyAffinoid.isLocallySpectralSpace
    ((quasiCompact_iff_isSpectralMap f).mp hf)

/-- **Quasi-compact base changes of a universally specializing morphism are closed**, the
topological input of Huber 1996, Lemma 1.3.4: in a pullback square `IsPullback p q f g` with `f`
universally specializing, `g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, if the base change
`q : X' ⟶ Y'` is quasi-compact then its underlying map is closed. -/
theorem UniversallySpecializing.isClosedMap_of_isPullback {X' Y' : AdicSpace.{u}} {p : X' ⟶ X}
    {q : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (hf : UniversallySpecializing f)
    (hs : IsPullback p q f g) (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy)
    (hq : QuasiCompact q) : IsClosedMap q.hom.base :=
  (hq.isClosedMap_iff_specializingMap (hf.of_isPullback hs hg hY').isAdic).mpr
    (hf.specializingMap_of_isPullback hs hg hY')

/-- **A quasi-compact universally specializing morphism is closed**: if `f : X ⟶ Y` is
quasi-compact and universally specializing and `Y` is locally stably sheafy, then the underlying
map of `f` is closed. -/
theorem UniversallySpecializing.isClosedMap {f : X ⟶ Y} (hf : UniversallySpecializing f)
    (hY : Y.IsLocallyStablySheafy) (hqc : QuasiCompact f) : IsClosedMap f.hom.base :=
  (hqc.isClosedMap_iff_specializingMap hf.isAdic).mpr (hf.specializingMap hY)

end TauCeti.AdicSpace
