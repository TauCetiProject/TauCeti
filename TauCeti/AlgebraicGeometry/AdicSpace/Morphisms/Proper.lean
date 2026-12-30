/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.AdicSpace.Morphisms.Universally.Specializing

/-!
# Proper and partially proper morphisms of adic spaces

A morphism `f : X ⟶ Y` of adic spaces is *proper* (`TauCeti.AdicSpace.IsProper`; Huber 1996,
Definition 1.3.2(ii)) if it is of +weakly finite type, that is quasi-compact and locally of
+weakly finite type, separated and universally closed. It is *partially proper*
(`TauCeti.AdicSpace.IsPartiallyProper`; Huber 1996, Definition 1.3.3(ii)) if it is locally of
+weakly finite type, separated and universally specializing.

The finiteness condition is the +weakly finite type of Huber 1996, Definition 1.2.1: it constrains
the rings of integral elements of the source, and is neither local finite type (the condition in
Mathlib's `AlgebraicGeometry.IsProper` for schemes) nor weak finite type. Separatedness
(`TauCeti.AdicSpace.IsSeparated`) contains the hypotheses under which the self-product `X ×_Y X`
exists, so a proper or partially proper morphism has a locally stably sheafy source. Universal
closedness and universal specialization test base changes along adic morphisms from locally
stably sheafy spaces only, the base changes along which fibre products are known to exist.

Closed maps are specializing, so a proper morphism is partially proper
(`TauCeti.AdicSpace.IsProper.isPartiallyProper`), and a quasi-compact partially proper morphism
is proper, so properness is partial properness together with quasi-compactness
(`TauCeti.AdicSpace.isProper_iff_isPartiallyProper_and_quasiCompact`; Huber 1996, Lemma 1.3.4).

## Main definitions

* `TauCeti.AdicSpace.IsProper`: proper morphisms of adic spaces.
* `TauCeti.AdicSpace.IsPartiallyProper`: partially proper morphisms of adic spaces.

## Main results

* `TauCeti.AdicSpace.IsProper.quasiCompact`, `TauCeti.AdicSpace.IsProper.isSeparated`,
  `TauCeti.AdicSpace.IsProper.universallyClosed`,
  `TauCeti.AdicSpace.IsProper.isWeaklyFiniteType`: the conditions making up properness, and their
  consequences.
* `TauCeti.AdicSpace.IsProper.comp_of_isClosedMap_or_surjective`: proper `f : X ⟶ Y` and
  `g : Y ⟶ Z` with self-products `X ×_Y X` and `X ×_Z X` compose if the comparison is closed on
  points or the diagonal of `f` is surjective on points. Under the same pullback assumptions,
  `IsProper.comp_of_isEmbedding_or_mono` covers a comparison embedding or a mono first factor.
* `TauCeti.AdicSpace.IsProper.isClosedMap`: a proper morphism to a locally stably sheafy adic space
  has closed underlying map.
* `TauCeti.AdicSpace.IsPartiallyProper.specializingMap`: a partially proper morphism to a locally
  stably sheafy adic space has specializing underlying map.
* `TauCeti.AdicSpace.IsProper.isPartiallyProper`: proper morphisms are partially proper.
* `TauCeti.AdicSpace.IsProper.of_isPullback`, `TauCeti.AdicSpace.IsPartiallyProper.of_isPullback`:
  proper and partially proper morphisms are stable under base change along adic morphisms from
  locally stably sheafy spaces.
* `TauCeti.AdicSpace.IsSeparated.isProper_of_universallyClosed_comp_of_surjective`:
  if `f ≫ g` is universally
  closed and `f` is surjective on points, then `g` is proper as soon as it is separated,
  quasi-compact and locally of +weakly finite type.
* `TauCeti.AdicSpace.isProper_iff_isPartiallyProper_and_quasiCompact`: a morphism is proper if
  and only if it is partially proper and quasi-compact.
* `TauCeti.AdicSpace.isProper_eq`, `TauCeti.AdicSpace.isPartiallyProper_eq`: both notions as
  infima of morphism properties.
* `TauCeti.AdicSpace.IsProper.respectsIso`, `TauCeti.AdicSpace.IsPartiallyProper.respectsIso`:
  both notions are invariant under isomorphisms of the source and of the target.
* `TauCeti.AdicSpace.isProper_id_iff`, `TauCeti.AdicSpace.isPartiallyProper_id_iff`: the
  identity of an adic space is proper, equivalently partially proper, exactly when the space is
  locally stably sheafy; `TauCeti.AdicSpace.IsProper.of_isIso` and
  `TauCeti.AdicSpace.IsPartiallyProper.of_isIso` treat isomorphisms.
* `TauCeti.AdicSpace.IsProper.of_isEmpty`, `TauCeti.AdicSpace.IsPartiallyProper.of_isEmpty`:
  morphisms out of the empty adic space are proper and partially proper.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, Aspects of
  Mathematics E30 (1996), §1.2, Definition 1.2.1 and Proposition 1.2.2, and §1.3, Definitions
  1.3.2 and 1.3.3 and Lemma 1.3.4.
* [Stacks, Tag 01W3] for composition of proper morphisms of schemes.
* [Stacks, Tag 01W4] for the base change of proper morphisms of schemes.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AdicSpace

universe u

variable {X Y : AdicSpace.{u}}

/-! ### Proper morphisms -/

/-- **Proper morphisms of adic spaces** (Huber 1996, Definition 1.3.2(ii)): `f : X ⟶ Y` is
*proper* if it is of +weakly finite type (quasi-compact and locally of +weakly finite type),
separated and universally closed.

The type is `MorphismProperty AdicSpace` written out, so that `IsProper` is visibly
proposition-valued and its namespace hosts the dot-notation API below. -/
def IsProper : ∀ ⦃X Y : AdicSpace.{u}⦄, (X ⟶ Y) → Prop := fun _ _ f ↦
  QuasiCompact f ∧ LocallyOfPlusWeaklyFiniteType f ∧ IsSeparated f ∧ UniversallyClosed f

/-- Unfolding lemma for `TauCeti.AdicSpace.IsProper`. -/
theorem isProper_iff (f : X ⟶ Y) :
    IsProper f ↔
      QuasiCompact f ∧ LocallyOfPlusWeaklyFiniteType f ∧ IsSeparated f ∧ UniversallyClosed f :=
  Iff.rfl

/-- A proper morphism is quasi-compact. -/
theorem IsProper.quasiCompact {f : X ⟶ Y} (hf : IsProper f) : QuasiCompact f :=
  hf.1

/-- A proper morphism is locally of +weakly finite type. -/
theorem IsProper.locallyOfPlusWeaklyFiniteType {f : X ⟶ Y} (hf : IsProper f) :
    LocallyOfPlusWeaklyFiniteType f :=
  hf.2.1

/-- A proper morphism is separated. -/
theorem IsProper.isSeparated {f : X ⟶ Y} (hf : IsProper f) : IsSeparated f :=
  hf.2.2.1

/-- A proper morphism is universally closed. -/
theorem IsProper.universallyClosed {f : X ⟶ Y} (hf : IsProper f) : UniversallyClosed f :=
  hf.2.2.2

/-- A proper morphism is locally of weakly finite type. -/
theorem IsProper.locallyOfWeaklyFiniteType {f : X ⟶ Y} (hf : IsProper f) :
    LocallyOfWeaklyFiniteType f :=
  hf.isSeparated.locallyOfWeaklyFiniteType

/-- A proper morphism is of weakly finite type. -/
theorem IsProper.isWeaklyFiniteType {f : X ⟶ Y} (hf : IsProper f) : IsWeaklyFiniteType f :=
  (isWeaklyFiniteType_iff f).mpr ⟨hf.locallyOfWeaklyFiniteType, hf.quasiCompact⟩

/-- A proper morphism is adic. -/
theorem IsProper.isAdic {f : X ⟶ Y} (hf : IsProper f) : IsAdic f :=
  hf.isSeparated.isAdic

/-- The source of a proper morphism is locally stably sheafy. -/
theorem IsProper.isLocallyStablySheafy {f : X ⟶ Y} (hf : IsProper f) :
    X.IsLocallyStablySheafy :=
  hf.isSeparated.isLocallyStablySheafy

/-- A proper morphism is universally specializing. -/
theorem IsProper.universallySpecializing {f : X ⟶ Y} (hf : IsProper f) :
    UniversallySpecializing f :=
  hf.universallyClosed.universallySpecializing

/-- **A proper morphism is closed** (Huber 1996, Definition 1.3.2): if `f : X ⟶ Y` is proper and
`Y` is locally stably sheafy, then the underlying map of `f` is closed. -/
theorem IsProper.isClosedMap {f : X ⟶ Y} (hf : IsProper f) (hY : Y.IsLocallyStablySheafy) :
    IsClosedMap f.hom.base :=
  hf.universallyClosed.isClosedMap hY

/-- `TauCeti.AdicSpace.IsProper` as an infimum of morphism properties. -/
theorem isProper_eq : @IsProper.{u} = (QuasiCompact ⊓ LocallyOfPlusWeaklyFiniteType ⊓
    (IsSeparated : MorphismProperty AdicSpace.{u}) ⊓ UniversallyClosed :
      MorphismProperty AdicSpace.{u}) := by
  ext X Y f
  rw [isProper_iff, ← and_assoc, ← and_assoc]
  rfl

/-- Properness is invariant under isomorphisms of the source and of the target. -/
instance IsProper.respectsIso : MorphismProperty.RespectsIso IsProper.{u} := by
  rw [isProper_eq]
  -- instance search does not apply `RespectsIso.inf` to the infimum with `IsSeparated`, which is
  -- typed as a function rather than as a `MorphismProperty`, so that step is supplied here
  have := MorphismProperty.RespectsIso.inf (QuasiCompact.{u} ⊓ LocallyOfPlusWeaklyFiniteType)
    IsSeparated
  exact .inf _ _

/-- **Isomorphisms are proper**: an isomorphism `f : X ⟶ Y` out of a locally stably sheafy adic
space is proper. -/
theorem IsProper.of_isIso (f : X ⟶ Y) [IsIso f] (hX : X.IsLocallyStablySheafy) : IsProper f :=
  ⟨QuasiCompact.of_isIso f, MorphismProperty.of_isIso _ f,
    IsSeparated.of_mono f (MorphismProperty.of_isIso _ f) hX, UniversallyClosed.of_isIso f⟩

/-- The identity of an adic space is proper exactly when the space is locally stably sheafy. -/
@[simp]
theorem isProper_id_iff : IsProper (𝟙 X) ↔ X.IsLocallyStablySheafy :=
  ⟨IsProper.isLocallyStablySheafy, IsProper.of_isIso _⟩

/-- **Morphisms out of the empty adic space are proper**: if the underlying space of `X` is
empty, every morphism `f : X ⟶ Y` of adic spaces is proper. -/
theorem IsProper.of_isEmpty (f : X ⟶ Y) [IsEmpty X.obj] : IsProper f :=
  ⟨QuasiCompact.of_isEmpty f, (LocallyOfFiniteType.of_isEmpty f).locallyOfPlusWeaklyFiniteType,
    IsSeparated.of_isEmpty f, UniversallyClosed.of_isEmpty f⟩

section Composition

open Topology

variable {Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
  [HasPullback f f] [HasPullback (f ≫ g) (f ≫ g)]

/-- Suppose `f` and `g` are proper and the self-products of `f` and `f ≫ g` exist. If the comparison
is closed on points or the first diagonal is surjective on points, the composite is proper. -/
theorem IsProper.comp_of_isClosedMap_or_surjective (hf : IsProper f) (hg : IsProper g)
    (h : IsClosedMap (pullback.mapDesc f f g).hom.base ∨
      Function.Surjective (pullback.diagonal f).hom.base) : IsProper (f ≫ g) :=
  (isProper_iff _).mpr ⟨QuasiCompact.isMultiplicative.comp_mem _ _ hf.quasiCompact hg.quasiCompact,
    hf.locallyOfPlusWeaklyFiniteType.comp hg.locallyOfPlusWeaklyFiniteType,
    hf.isSeparated.comp_of_isClosedMap_or_surjective hg.isSeparated h,
    hf.universallyClosed.comp hg.universallyClosed⟩

/-- For proper `f` and `g` with self-products of `f` and `f ≫ g`, the composite is proper if
the comparison is a topological embedding or `f` is mono. -/
theorem IsProper.comp_of_isEmbedding_or_mono (hf : IsProper f) (hg : IsProper g)
    (h : IsEmbedding (pullback.mapDesc f f g).hom.base ∨ Mono f) :
    IsProper (f ≫ g) :=
  hf.comp_of_isClosedMap_or_surjective hg
    (hg.isSeparated.isClosedMap_mapDesc_or_surjective_diagonal hf.locallyOfWeaklyFiniteType h)

end Composition

/-- **Properness descends along surjections**: let `f : X ⟶ Y` be surjective on points and let
`g : Y ⟶ Z` be separated, quasi-compact and locally of +weakly finite type. If `f ≫ g` is
universally closed, then `g` is proper. -/
theorem IsSeparated.isProper_of_universallyClosed_comp_of_surjective
    {Z : AdicSpace.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsSeparated g) (hqc : QuasiCompact g) (hft : LocallyOfPlusWeaklyFiniteType g)
    (hfg : UniversallyClosed (f ≫ g)) (hf : Function.Surjective f.hom.base) : IsProper g :=
  ⟨hqc, hft, hg, hfg.of_comp_of_surjective hg.locallyOfWeaklyFiniteType hf⟩

/-- **Base-change stability of properness** (Huber 1996, Proposition 1.2.2 and §1.3; [Stacks,
Tag 01W4] for schemes): in a pullback square `IsPullback p q f g` with `f : X ⟶ Y` proper,
`g : Y' ⟶ Y` adic and `Y'` locally stably sheafy, the base change `q : X' ⟶ Y'` is proper. -/
theorem IsProper.of_isPullback {X' Y' : AdicSpace.{u}} {p : X' ⟶ X} {q : X' ⟶ Y'} {f : X ⟶ Y}
    {g : Y' ⟶ Y} (hf : IsProper f) (hs : IsPullback p q f g) (hg : IsAdic g)
    (hY' : Y'.IsLocallyStablySheafy) : IsProper q :=
  ⟨hf.quasiCompact.of_isPullback hs hf.locallyOfWeaklyFiniteType hg hY',
    hf.locallyOfPlusWeaklyFiniteType.of_isPullback hs hg hY',
    hf.isSeparated.of_isPullback hs hg hY', hf.universallyClosed.of_isPullback hs hg hY'⟩

/-! ### Partially proper morphisms -/

/-- **Partially proper morphisms of adic spaces** (Huber 1996, Definition 1.3.3(ii)):
`f : X ⟶ Y` is *partially proper* if it is locally of +weakly finite type, separated and
universally specializing.

The type is `MorphismProperty AdicSpace` written out, so that `IsPartiallyProper` is visibly
proposition-valued and its namespace hosts the dot-notation API below. -/
def IsPartiallyProper : ∀ ⦃X Y : AdicSpace.{u}⦄, (X ⟶ Y) → Prop := fun _ _ f ↦
  LocallyOfPlusWeaklyFiniteType f ∧ IsSeparated f ∧ UniversallySpecializing f

/-- Unfolding lemma for `TauCeti.AdicSpace.IsPartiallyProper`. -/
theorem isPartiallyProper_iff (f : X ⟶ Y) :
    IsPartiallyProper f ↔
      LocallyOfPlusWeaklyFiniteType f ∧ IsSeparated f ∧ UniversallySpecializing f :=
  Iff.rfl

/-- A partially proper morphism is locally of +weakly finite type. -/
theorem IsPartiallyProper.locallyOfPlusWeaklyFiniteType {f : X ⟶ Y} (hf : IsPartiallyProper f) :
    LocallyOfPlusWeaklyFiniteType f :=
  hf.1

/-- A partially proper morphism is separated. -/
theorem IsPartiallyProper.isSeparated {f : X ⟶ Y} (hf : IsPartiallyProper f) : IsSeparated f :=
  hf.2.1

/-- A partially proper morphism is universally specializing. -/
theorem IsPartiallyProper.universallySpecializing {f : X ⟶ Y} (hf : IsPartiallyProper f) :
    UniversallySpecializing f :=
  hf.2.2

/-- A partially proper morphism is locally of weakly finite type. -/
theorem IsPartiallyProper.locallyOfWeaklyFiniteType {f : X ⟶ Y} (hf : IsPartiallyProper f) :
    LocallyOfWeaklyFiniteType f :=
  hf.isSeparated.locallyOfWeaklyFiniteType

/-- A partially proper morphism is adic. -/
theorem IsPartiallyProper.isAdic {f : X ⟶ Y} (hf : IsPartiallyProper f) : IsAdic f :=
  hf.isSeparated.isAdic

/-- The source of a partially proper morphism is locally stably sheafy. -/
theorem IsPartiallyProper.isLocallyStablySheafy {f : X ⟶ Y} (hf : IsPartiallyProper f) :
    X.IsLocallyStablySheafy :=
  hf.isSeparated.isLocallyStablySheafy

/-- **A partially proper morphism is specializing**: if `f : X ⟶ Y` is partially proper and `Y`
is locally stably sheafy, then the underlying map of `f` is specializing. -/
theorem IsPartiallyProper.specializingMap {f : X ⟶ Y} (hf : IsPartiallyProper f)
    (hY : Y.IsLocallyStablySheafy) : SpecializingMap f.hom.base :=
  hf.universallySpecializing.specializingMap hY

/-- **Proper morphisms are partially proper** (one direction of Huber 1996, Lemma 1.3.4). -/
theorem IsProper.isPartiallyProper {f : X ⟶ Y} (hf : IsProper f) : IsPartiallyProper f :=
  ⟨hf.locallyOfPlusWeaklyFiniteType, hf.isSeparated, hf.universallySpecializing⟩

/-- **A quasi-compact partially proper morphism is proper** (Huber 1996, Lemma 1.3.4): a
quasi-compact universally specializing morphism is universally closed. -/
theorem IsPartiallyProper.isProper {f : X ⟶ Y} (hf : IsPartiallyProper f) (hqc : QuasiCompact f) :
    IsProper f :=
  ⟨hqc, hf.locallyOfPlusWeaklyFiniteType, hf.isSeparated,
    hf.universallySpecializing.universallyClosed hqc⟩

/-- **Proper equals partially proper and quasi-compact** (Huber 1996, Lemma 1.3.4), for any
morphism of adic spaces, with no analyticity hypothesis. -/
theorem isProper_iff_isPartiallyProper_and_quasiCompact (f : X ⟶ Y) :
    IsProper f ↔ IsPartiallyProper f ∧ QuasiCompact f :=
  ⟨fun hf ↦ ⟨hf.isPartiallyProper, hf.quasiCompact⟩, fun hf ↦ hf.1.isProper hf.2⟩

/-- **Base-change stability of partial properness** (Huber 1996, Proposition 1.2.2 and §1.3): in
a pullback square `IsPullback p q f g` with `f : X ⟶ Y` partially proper, `g : Y' ⟶ Y` adic and
`Y'` locally stably sheafy, the base change `q : X' ⟶ Y'` is partially proper. -/
theorem IsPartiallyProper.of_isPullback {X' Y' : AdicSpace.{u}} {p : X' ⟶ X} {q : X' ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (hf : IsPartiallyProper f) (hs : IsPullback p q f g)
    (hg : IsAdic g) (hY' : Y'.IsLocallyStablySheafy) : IsPartiallyProper q :=
  ⟨hf.locallyOfPlusWeaklyFiniteType.of_isPullback hs hg hY',
    hf.isSeparated.of_isPullback hs hg hY', hf.universallySpecializing.of_isPullback hs hg hY'⟩

/-- `TauCeti.AdicSpace.IsPartiallyProper` as an infimum of morphism properties. -/
theorem isPartiallyProper_eq : @IsPartiallyProper.{u} = (LocallyOfPlusWeaklyFiniteType ⊓
    (IsSeparated : MorphismProperty AdicSpace.{u}) ⊓ UniversallySpecializing :
      MorphismProperty AdicSpace.{u}) := by
  ext X Y f
  rw [isPartiallyProper_iff, ← and_assoc]
  rfl

/-- Partial properness is invariant under isomorphisms of the source and of the target. -/
instance IsPartiallyProper.respectsIso : MorphismProperty.RespectsIso IsPartiallyProper.{u} := by
  rw [isPartiallyProper_eq]
  -- as for `TauCeti.AdicSpace.IsProper.respectsIso`
  have := MorphismProperty.RespectsIso.inf LocallyOfPlusWeaklyFiniteType.{u} IsSeparated
  exact .inf _ _

/-- **Isomorphisms are partially proper**: an isomorphism `f : X ⟶ Y` out of a locally stably
sheafy adic space is partially proper. -/
theorem IsPartiallyProper.of_isIso (f : X ⟶ Y) [IsIso f] (hX : X.IsLocallyStablySheafy) :
    IsPartiallyProper f :=
  (IsProper.of_isIso f hX).isPartiallyProper

/-- The identity of an adic space is partially proper exactly when the space is locally stably
sheafy. -/
@[simp]
theorem isPartiallyProper_id_iff : IsPartiallyProper (𝟙 X) ↔ X.IsLocallyStablySheafy :=
  ⟨IsPartiallyProper.isLocallyStablySheafy, IsPartiallyProper.of_isIso _⟩

/-- **Morphisms out of the empty adic space are partially proper**: if the underlying space of `X`
is empty, every morphism `f : X ⟶ Y` of adic spaces is partially proper. -/
theorem IsPartiallyProper.of_isEmpty (f : X ⟶ Y) [IsEmpty X.obj] : IsPartiallyProper f :=
  (IsProper.of_isEmpty f).isPartiallyProper

end TauCeti.AdicSpace
