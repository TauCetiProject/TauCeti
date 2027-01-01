/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.Basic

/-!
# Morphisms of algebraic spaces locally of finite presentation

A morphism of algebraic spaces is *locally of finite presentation*,
`Spaces.LocallyOfFinitePresentationSpace`, if it is étale locally (`Spaces.EtaleLocal`) a morphism
of schemes which is locally of finite presentation (Stacks, Definition 67.28.1 (03XP)).

The property of morphisms of schemes is étale local on the source and on the target and stable under
postcomposition with open immersions. So being locally of finite presentation may be tested on any
étale chart, agrees with the notion for schemes and for morphisms representable by schemes, and is
stable under composition and base change. It may also be tested after composition with an étale
atlas of the source, and after base change to an étale atlas of the target.

As for `Spaces.EtaleLocal`, the predicate is defined for all morphisms of presheaves on schemes, and
the results that need a chart of a presheaf ask only for an étale atlas.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFinitePresentationSpace`: the property.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFinitePresentationSpace.iff_forall_square` and
  `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFinitePresentationSpace.iff_of_etaleAtlas`: tests on
  étale charts.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFinitePresentationSpace.yoneda_map_iff` and
  `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFinitePresentationSpace.iff_presheaf`: agreement with
  schemes and with morphisms representable by schemes.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFinitePresentationSpace.comp` and
  `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFinitePresentationSpace.of_isPullback`: stability under
  composition and base change.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFinitePresentationSpace.iff_comp_of_etaleAtlas` and
  `iff_pullback_snd_of_etaleAtlas` in the same namespace:
  locality on the source and on the target.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFinitePresentationSpace.locallyOfFiniteTypeSpace`:
  morphisms locally of finite presentation are locally of finite type.
* `iff_locallyOfFiniteTypeSpace_of_etaleAtlas` and `iff_locallyOfFiniteTypeSpace` in the same
  namespace: the two notions agree if the target has an étale atlas by a locally Noetherian scheme,
  in particular if it is a locally Noetherian scheme.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFinitePresentationSpace.of_comp`: cancellation.

## References

* [Stacks Project, Definition 67.28.1](https://stacks.math.columbia.edu/tag/03XP)
* [Stacks Project, Lemma 67.28.2](https://stacks.math.columbia.edu/tag/03XQ)
* [Stacks Project, Lemma 67.28.3](https://stacks.math.columbia.edu/tag/03XR)
* [Stacks Project, Lemma 67.28.5](https://stacks.math.columbia.edu/tag/0464)
* [Stacks Project, Lemma 67.28.9](https://stacks.math.columbia.edu/tag/05WT)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-- A morphism of algebraic spaces is *locally of finite presentation* if it is étale locally a
morphism of schemes which is locally of finite presentation (Stacks, Definition 67.28.1 (03XP)). -/
@[stacks 03XP]
def LocallyOfFinitePresentationSpace : MorphismProperty SchemePresheaf.{u} :=
  EtaleLocal @LocallyOfFinitePresentation

/-- Unfolds `LocallyOfFinitePresentationSpace` to `EtaleLocal`. -/
theorem locallyOfFinitePresentationSpace_def :
    LocallyOfFinitePresentationSpace.{u} = EtaleLocal @LocallyOfFinitePresentation :=
  (rfl)

namespace LocallyOfFinitePresentationSpace

/-- Being locally of finite presentation may be tested on any étale chart: for a morphism `f : F ⟶
G` of algebraic spaces, it means that `h` is locally of finite presentation for every square `a ≫ f
= h ≫ b` with `a` and `b` étale morphisms from schemes. -/
theorem iff_forall_square (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G} :
    LocallyOfFinitePresentationSpace f ↔
      ∀ ⦃U V : Scheme.{u}⦄ (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V),
        MorphismProperty.presheaf @Etale a → MorphismProperty.presheaf @Etale b →
          a ≫ f = yoneda.map h ≫ b → LocallyOfFinitePresentation h :=
  EtaleLocal.iff_forall_square hF hG

/-- Being locally of finite presentation may be tested on a single square `a ≫ f = h ≫ b` with `a`
an étale atlas and `b` étale. In particular it may be tested, for a morphism to a scheme, on its
composite with an étale atlas. -/
theorem iff_of_etaleAtlas {f : F ⟶ G} {U V : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    {b : yoneda.obj V ⟶ G} {h : U ⟶ V} (ha : EtaleAtlas a)
    (hb : MorphismProperty.presheaf @Etale b) (w : a ≫ f = yoneda.map h ≫ b) :
    LocallyOfFinitePresentationSpace f ↔ LocallyOfFinitePresentation h :=
  EtaleLocal.iff_of_etaleAtlas ha hb w

/-- **Agreement with schemes.** A morphism of schemes is locally of finite presentation as a
morphism of algebraic spaces exactly when it is locally of finite presentation. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    LocallyOfFinitePresentationSpace (yoneda.map f) ↔ LocallyOfFinitePresentation f :=
  EtaleLocal.yoneda_map_iff

/-- **Agreement on representable morphisms.** A morphism to an algebraic space which is
representable by schemes is locally of finite presentation exactly when its base changes to schemes
are locally of finite presentation. -/
theorem iff_presheaf (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G}
    (hf : yoneda.relativelyRepresentable f) :
    LocallyOfFinitePresentationSpace f ↔ MorphismProperty.presheaf @LocallyOfFinitePresentation f :=
  EtaleLocal.iff_presheaf hG hf

/-- **Composites** of morphisms which are locally of finite presentation are locally of finite
presentation (Stacks, Lemma 67.28.2 (03XQ)). -/
@[stacks 03XQ]
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : LocallyOfFinitePresentationSpace f)
    (hg : LocallyOfFinitePresentationSpace g) :
    LocallyOfFinitePresentationSpace (f ≫ g) :=
  have : IsStableUnderComposition @LocallyOfFinitePresentation.{u} :=
    IsMultiplicative.toIsStableUnderComposition
  EtaleLocal.comp hf hg

/-- Morphisms locally of finite presentation are stable under composition. -/
instance isStableUnderComposition : LocallyOfFinitePresentationSpace.{u}.IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ hf.comp hg⟩

/-- Being locally of finite presentation is invariant under isomorphism. -/
instance respectsIso : LocallyOfFinitePresentationSpace.{u}.RespectsIso :=
  EtaleLocal.respectsIso _

/-- The identity of an algebraic space is locally of finite presentation. -/
theorem id (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) :
    LocallyOfFinitePresentationSpace (𝟙 F) :=
  have : ContainsIdentities @LocallyOfFinitePresentation.{u} :=
    IsMultiplicative.toContainsIdentities
  EtaleLocal.id hF

/-- **Base changes** of morphisms which are locally of finite presentation are locally of finite
presentation (Stacks, Lemma 67.28.3 (03XR)). -/
@[stacks 03XR]
theorem of_isPullback {E : SchemePresheaf.{u}} {fst : E ⟶ F} {snd : E ⟶ G} {f : F ⟶ H} {g : G ⟶ H}
    (sq : IsPullback fst snd f g)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c)
    (hf : LocallyOfFinitePresentationSpace f) :
    LocallyOfFinitePresentationSpace snd :=
  EtaleLocal.of_isPullback sq hG hf

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is locally of finite presentation,
so is the second projection `F ×_H G ⟶ G` for every `g : G ⟶ H` from an algebraic space. -/
theorem pullback_snd {f : F ⟶ H} (hf : LocallyOfFinitePresentationSpace f)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (g : G ⟶ H) :
    LocallyOfFinitePresentationSpace (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hG

/-- **Locality on the source.** Being locally of finite presentation may be tested after composition
with an étale atlas of the source. -/
theorem iff_comp_of_etaleAtlas {f : F ⟶ G} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : EtaleAtlas a) :
    LocallyOfFinitePresentationSpace f ↔ LocallyOfFinitePresentationSpace (a ≫ f) :=
  EtaleLocal.iff_comp_of_etaleAtlas ha

/-- **Locality on the target.** Being locally of finite presentation may be tested after base change
to an étale atlas of the target. -/
theorem iff_pullback_snd_of_etaleAtlas {f : F ⟶ G} {V : Scheme.{u}} {b : yoneda.obj V ⟶ G}
    (hb : EtaleAtlas b) :
    LocallyOfFinitePresentationSpace f ↔ LocallyOfFinitePresentationSpace (pullback.snd f b) :=
  EtaleLocal.iff_pullback_snd_of_etaleAtlas hb

/-- Morphisms locally of finite presentation are locally of finite type (Stacks, Lemma 67.28.5
(0464)). -/
@[stacks 0464]
theorem locallyOfFiniteTypeSpace {f : F ⟶ G} (hf : LocallyOfFinitePresentationSpace f) :
    LocallyOfFiniteTypeSpace f :=
  locallyOfFiniteTypeSpace_def ▸ EtaleLocal.mono (P := @LocallyOfFinitePresentation)
    (Q := @LocallyOfFiniteType)
    (fun _ _ g (_ : LocallyOfFinitePresentation g) ↦ (inferInstance : LocallyOfFiniteType g)) _ hf

/-- A morphism of algebraic spaces whose target has an étale atlas by a locally Noetherian scheme is
locally of finite presentation exactly when it is locally of finite type. -/
theorem iff_locallyOfFiniteTypeSpace_of_etaleAtlas {V : Scheme.{u}} [IsLocallyNoetherian V]
    {b : yoneda.obj V ⟶ G} (hb : EtaleAtlas b) {f : F ⟶ G} :
    LocallyOfFinitePresentationSpace f ↔ LocallyOfFiniteTypeSpace f := by
  refine ⟨fun hf ↦ hf.locallyOfFiniteTypeSpace, fun hf ↦ (iff_pullback_snd_of_etaleAtlas hb).2 ?_⟩
  have hf := (LocallyOfFiniteTypeSpace.iff_pullback_snd_of_etaleAtlas hb).1 hf
  rw [locallyOfFiniteTypeSpace_def] at hf
  obtain ⟨U, W, a, c, h, ha, hc, w, hh⟩ := EtaleLocal.iff_exists_square.1 hf
  -- `W` is étale over `V`, hence locally Noetherian.
  obtain ⟨c, rfl⟩ := yoneda.map_surjective c
  have : Etale c := MorphismProperty.relative_map_iff.1 hc
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian c
  rw [locallyOfFinitePresentationSpace_def]
  exact EtaleLocal.iff_exists_square.2
    ⟨U, W, a, _, h, ha, hc, w, LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 hh⟩

/-- A morphism from an algebraic space to a locally Noetherian scheme is locally of finite
presentation exactly when it is locally of finite type. -/
theorem iff_locallyOfFiniteTypeSpace {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    {f : F ⟶ yoneda.obj Y} : LocallyOfFinitePresentationSpace f ↔ LocallyOfFiniteTypeSpace f :=
  iff_locallyOfFiniteTypeSpace_of_etaleAtlas (.of_isIso (𝟙 _))

/-- If `f ≫ g` is locally of finite presentation and `g` is locally of finite type, then `f` is
locally of finite presentation (Stacks, Lemma 67.28.9 (05WT)). -/
@[stacks 05WT]
theorem of_comp (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    {f : F ⟶ G} {g : G ⟶ H} (hfg : LocallyOfFinitePresentationSpace (f ≫ g))
    (hg : LocallyOfFiniteTypeSpace g) : LocallyOfFinitePresentationSpace f :=
  EtaleLocal.of_comp (P := @LocallyOfFinitePresentation) (Q := @LocallyOfFiniteType) hF hfg
    (locallyOfFiniteTypeSpace_def ▸ hg)

end LocallyOfFinitePresentationSpace

namespace AlgSpace

/-- Morphisms of algebraic spaces locally of finite presentation are stable under base change. -/
instance locallyOfFinitePresentationSpace_isStableUnderBaseChange :
    (LocallyOfFinitePresentationSpace.inverseImage toPresheaf.{u}).IsStableUnderBaseChange :=
  etaleLocal_isStableUnderBaseChange _

/-- Morphisms of algebraic spaces locally of finite presentation are stable under composition and
contain the identities. -/
instance locallyOfFinitePresentationSpace_isMultiplicative :
    (LocallyOfFinitePresentationSpace.inverseImage toPresheaf.{u}).IsMultiplicative :=
  etaleLocal_isMultiplicative _

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
