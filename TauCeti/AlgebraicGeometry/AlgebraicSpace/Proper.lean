/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.UniversallyClosed
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal.Descent
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic

/-!
# Proper morphisms of algebraic spaces

A morphism of algebraic spaces is *proper*, `Spaces.IsProperSpace`, if it is separated, locally of
finite type, quasi-compact and universally closed (Stacks, Definition 67.40.1 (03ZM)).

Being proper agrees with the notion for schemes and for morphisms representable by schemes, is
stable under composition and base change, and may be tested after base change along a morphism
representable by fpqc covers, in particular an étale atlas or an fppf cover.

As for the four conditions, the predicate is defined for all morphisms of presheaves on schemes, and
the results ask only for the parts of being an algebraic space that they use.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.IsProperSpace`: the property.
* `TauCeti.AlgebraicGeometry.Spaces.IsProperSpace.yoneda_map_iff` and
  `TauCeti.AlgebraicGeometry.Spaces.IsProperSpace.iff_presheaf`: agreement with schemes and with
  morphisms representable by schemes.
* `TauCeti.AlgebraicGeometry.Spaces.IsProperSpace.comp` and
  `TauCeti.AlgebraicGeometry.Spaces.IsProperSpace.of_isPullback`: stability under composition and
  base change.
* `TauCeti.AlgebraicGeometry.Spaces.IsProperSpace.iff_pullback_snd_of_isFpqcCover`: locality on the
  target.
* `TauCeti.AlgebraicGeometry.Spaces.IsProperSpace.of_comp` and
  `TauCeti.AlgebraicGeometry.Spaces.IsProperSpace.of_comp_surjective`: cancellation.

## References

* [Stacks Project, Definition 67.40.1](https://stacks.math.columbia.edu/tag/03ZM)
* [Stacks Project, Lemma 67.40.3](https://stacks.math.columbia.edu/tag/04WP)
* [Stacks Project, Lemma 67.40.4](https://stacks.math.columbia.edu/tag/04XY)
* [Stacks Project, Lemma 67.40.6](https://stacks.math.columbia.edu/tag/04NX)
* [Stacks Project, Lemma 67.40.7](https://stacks.math.columbia.edu/tag/08AJ)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-- A morphism of algebraic spaces is *proper* if it is separated, locally of finite type,
quasi-compact and universally closed (Stacks, Definition 67.40.1 (03ZM)). -/
@[stacks 03ZM]
def IsProperSpace : MorphismProperty SchemePresheaf.{u} :=
  IsSeparatedSpace ⊓ LocallyOfFiniteTypeSpace ⊓ QuasiCompactSpace ⊓ UniversallyClosedSpace

/-- Unfolds `IsProperSpace` to an infimum of properties of morphisms. -/
theorem isProperSpace_def : IsProperSpace.{u} =
    IsSeparatedSpace ⊓ LocallyOfFiniteTypeSpace ⊓ QuasiCompactSpace ⊓ UniversallyClosedSpace :=
  (rfl)

/-- A morphism is proper exactly when it is separated, locally of finite type, quasi-compact and
universally closed. -/
theorem isProperSpace_iff {f : F ⟶ G} :
    IsProperSpace f ↔ IsSeparatedSpace f ∧ LocallyOfFiniteTypeSpace f ∧ QuasiCompactSpace f ∧
      UniversallyClosedSpace f := by
  simp only [isProperSpace_def, MorphismProperty.inf_iff, and_assoc]

namespace IsProperSpace

/-- A proper morphism is separated. -/
theorem isSeparatedSpace {f : F ⟶ G} (hf : IsProperSpace f) : IsSeparatedSpace f :=
  (isProperSpace_iff.1 hf).1

/-- A proper morphism is locally of finite type. -/
theorem locallyOfFiniteTypeSpace {f : F ⟶ G} (hf : IsProperSpace f) : LocallyOfFiniteTypeSpace f :=
  (isProperSpace_iff.1 hf).2.1

/-- A proper morphism is quasi-compact. -/
theorem quasiCompactSpace {f : F ⟶ G} (hf : IsProperSpace f) : QuasiCompactSpace f :=
  (isProperSpace_iff.1 hf).2.2.1

/-- A proper morphism is universally closed. -/
theorem universallyClosedSpace {f : F ⟶ G} (hf : IsProperSpace f) : UniversallyClosedSpace f :=
  (isProperSpace_iff.1 hf).2.2.2

/-- Being proper is invariant under isomorphism. -/
instance respectsIso : IsProperSpace.{u}.RespectsIso := by
  rw [isProperSpace_def]
  infer_instance

/-- **Agreement on representable morphisms.** A morphism to an algebraic space which is
representable by schemes is proper exactly when its base changes to schemes are proper. -/
theorem iff_presheaf (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G}
    (hf : yoneda.relativelyRepresentable f) :
    IsProperSpace f ↔ MorphismProperty.presheaf @IsProper f := by
  rw [isProperSpace_iff, IsSeparatedSpace.iff_presheaf hf,
    LocallyOfFiniteTypeSpace.iff_presheaf hG hf, QuasiCompactSpace.iff_presheaf hf,
    UniversallyClosedSpace.iff_presheaf hf]
  refine ⟨fun ⟨h₁, h₂, _, h₄⟩ ↦ relative_of_snd hf fun T g ↦ ?_, fun h ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · have := h₁.property_snd g
    have := h₂.property_snd g
    have := h₄.property_snd g
    exact { }
  all_goals
    refine relative_monotone (fun _ _ k (hk : IsProper k) ↦ ?_) _ h
    infer_instance

/-- **Agreement with schemes.** A morphism of schemes is proper as a morphism of algebraic spaces
exactly when it is proper. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    IsProperSpace (yoneda.map f) ↔ IsProper f :=
  (iff_presheaf ⟨Y, 𝟙 _, .of_isIso _⟩ (.map yoneda f)).trans relative_map_iff

/-- The identity of an algebraic space is proper. -/
theorem id (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) : IsProperSpace (𝟙 F) :=
  isProperSpace_iff.2 ⟨IsSeparatedSpace.isMultiplicative.id_mem F, .id hF,
    QuasiCompactSpace.containsIdentities.id_mem F, UniversallyClosedSpace.isMultiplicative.id_mem F⟩

/-- **Base changes** of proper morphisms are proper (Stacks, Lemma 67.40.3 (04WP)). -/
@[stacks 04WP]
theorem of_isPullback {E : SchemePresheaf.{u}} {fst : E ⟶ F} {snd : E ⟶ G} {f : F ⟶ H} {g : G ⟶ H}
    (sq : IsPullback fst snd f g)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (hf : IsProperSpace f) :
    IsProperSpace snd :=
  isProperSpace_iff.2 ⟨IsSeparatedSpace.isStableUnderBaseChange.of_isPullback sq
      hf.isSeparatedSpace,
    hf.locallyOfFiniteTypeSpace.of_isPullback sq hG,
    QuasiCompactSpace.isStableUnderBaseChange.of_isPullback sq hf.quasiCompactSpace,
    UniversallyClosedSpace.isStableUnderBaseChange.of_isPullback sq hf.universallyClosedSpace⟩

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is proper, so is the second
projection `F ×_H G ⟶ G` for every `g : G ⟶ H` from an algebraic space. -/
theorem pullback_snd {f : F ⟶ H} (hf : IsProperSpace f)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (g : G ⟶ H) :
    IsProperSpace (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hG

/-- The source of a proper morphism has an étale atlas. -/
theorem exists_etaleAtlas {f : F ⟶ G} (hf : IsProperSpace f) :
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a :=
  (locallyOfFiniteTypeSpace_def.{u} ▸ hf.locallyOfFiniteTypeSpace :
    EtaleLocal @LocallyOfFiniteType f).exists_etaleAtlas

/-- **Composites** of proper morphisms are proper (Stacks, Lemma 67.40.4 (04XY)). -/
@[stacks 04XY]
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : IsProperSpace f) (hg : IsProperSpace g) :
    IsProperSpace (f ≫ g) :=
  isProperSpace_iff.2 ⟨hf.isSeparatedSpace.comp hg.isSeparatedSpace,
    hf.locallyOfFiniteTypeSpace.comp hg.locallyOfFiniteTypeSpace,
    hf.quasiCompactSpace.comp_of_exists_etaleAtlas_pullback hg.quasiCompactSpace fun T _ t ↦
      (hg.pullback_snd ⟨T, 𝟙 _, .of_isIso _⟩ t).exists_etaleAtlas,
    hf.universallyClosedSpace.comp hg.universallyClosedSpace⟩

/-- Proper morphisms are stable under composition. -/
instance isStableUnderComposition : IsProperSpace.{u}.IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ hf.comp hg⟩

/-- If `f ≫ g` is proper and `g` is a separated morphism of algebraic spaces, then `f` is proper
(Stacks, Lemma 67.40.6 (04NX)). Of `G` and `H` only étale atlases are needed. -/
@[stacks 04NX]
theorem of_comp (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b)
    (hH : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ H), EtaleAtlas c) {f : F ⟶ G} {g : G ⟶ H}
    (hfg : IsProperSpace (f ≫ g)) (hg : IsSeparatedSpace g) : IsProperSpace f :=
  isProperSpace_iff.2 ⟨hfg.isSeparatedSpace.of_comp,
    hfg.locallyOfFiniteTypeSpace.of_comp hfg.exists_etaleAtlas hG hH,
    hfg.quasiCompactSpace.of_comp_of_exists_etaleAtlas_pullback hg.isQuasiSeparatedSpace
      fun T _ t ↦ (hfg.pullback_snd ⟨T, 𝟙 _, .of_isIso _⟩ t).exists_etaleAtlas,
    hfg.universallyClosedSpace.of_comp hg⟩

/-- If `p : E ⟶ F` is surjective on points and `p ≫ f` is proper, then `f` is proper as soon as it
is separated and locally of finite type (Stacks, Lemma 67.40.7 (08AJ)). -/
@[stacks 08AJ]
theorem of_comp_surjective {E : SchemePresheaf.{u}} {p : E ⟶ F} {f : F ⟶ G}
    (h : IsProperSpace (p ≫ f)) (hp : SurjectiveOnPoints p) (hf : IsSeparatedSpace f)
    (hf' : LocallyOfFiniteTypeSpace f) : IsProperSpace f :=
  isProperSpace_iff.2 ⟨hf, hf', h.quasiCompactSpace.of_comp_surjective hp,
    h.universallyClosedSpace.of_comp_surjective hp⟩

/-- If the base change of a morphism `f : F ⟶ G` of algebraic spaces along a morphism `b : G' ⟶ G`
representable by fpqc covers is proper, then so is `f`. Of `F` and `G` only étale atlases and
representable diagonals are needed. -/
theorem of_pullback_snd_of_isFpqcCover
    (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) (hF' : RepresentableDiagonal F)
    (hG : ∃ (V : Scheme.{u}) (c : yoneda.obj V ⟶ G), EtaleAtlas c) (hG' : RepresentableDiagonal G)
    {E : SchemePresheaf.{u}} {b : E ⟶ G} (hb : MorphismProperty.presheaf @IsFpqcCover b)
    {f : F ⟶ G} (h : IsProperSpace (pullback.snd f b)) : IsProperSpace f := by
  refine isProperSpace_iff.2 ⟨(IsSeparatedSpace.iff_pullback_snd_of_isFpqcCover hF' hb).2
      h.isSeparatedSpace, ?_,
    (QuasiCompactSpace.iff_pullback_snd_of_isFpqcCover hb).2 h.quasiCompactSpace,
    (UniversallyClosedSpace.iff_pullback_snd_of_isFpqcCover hb).2 h.universallyClosedSpace⟩
  have h' := h.locallyOfFiniteTypeSpace
  rw [locallyOfFiniteTypeSpace_def] at h' ⊢
  exact EtaleLocal.of_pullback_snd_of_isFpqcCover hb hF hG hG' h'

/-- **Locality on the target.** Let `b : E ⟶ G` be a morphism of algebraic spaces representable by
fpqc covers, for instance by fppf covers (`presheaf_isFpqcCover_of_fppf`). Then a morphism
`f : F ⟶ G` of algebraic spaces is proper exactly when its base change along `b` is. -/
theorem iff_pullback_snd_of_isFpqcCover
    (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) (hF' : RepresentableDiagonal F)
    (hG : ∃ (V : Scheme.{u}) (c : yoneda.obj V ⟶ G), EtaleAtlas c) (hG' : RepresentableDiagonal G)
    {E : SchemePresheaf.{u}} (hE : ∃ (W : Scheme.{u}) (e : yoneda.obj W ⟶ E), EtaleAtlas e)
    {b : E ⟶ G} (hb : MorphismProperty.presheaf @IsFpqcCover b) {f : F ⟶ G} :
    IsProperSpace f ↔ IsProperSpace (pullback.snd f b) :=
  ⟨fun h ↦ h.pullback_snd hE b, of_pullback_snd_of_isFpqcCover hF hF' hG hG' hb⟩

/-- **Locality on the target**, for an étale atlas. Of `F` only the representable diagonal is
needed. -/
theorem iff_pullback_snd_of_etaleAtlas (hF : RepresentableDiagonal F) {V : Scheme.{u}}
    {b : yoneda.obj V ⟶ G} (hb : EtaleAtlas b) {f : F ⟶ G} :
    IsProperSpace f ↔ IsProperSpace (pullback.snd f b) := by
  rw [isProperSpace_iff, isProperSpace_iff, IsSeparatedSpace.iff_pullback_snd_of_etaleAtlas hF hb,
    LocallyOfFiniteTypeSpace.iff_pullback_snd_of_etaleAtlas hb,
    QuasiCompactSpace.iff_pullback_snd_of_etaleAtlas hb,
    UniversallyClosedSpace.iff_pullback_snd_of_etaleAtlas hb]

end IsProperSpace

namespace AlgSpace

/-- Proper morphisms of algebraic spaces are stable under base change. -/
instance isProperSpace_isStableUnderBaseChange :
    (IsProperSpace.inverseImage toPresheaf.{u}).IsStableUnderBaseChange where
  of_isPullback sq hf := IsProperSpace.of_isPullback (sq.map toPresheaf)
    (IsAlgebraicSpace.exists_etaleAtlas (ObjectProperty.FullSubcategory.property _)) hf

/-- Proper morphisms of algebraic spaces are stable under composition and contain the
identities. -/
instance isProperSpace_isMultiplicative :
    (IsProperSpace.inverseImage toPresheaf.{u}).IsMultiplicative where
  id_mem F := .id F.property.exists_etaleAtlas
  comp_mem _ _ hf hg := IsProperSpace.comp hf hg

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
