/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic

/-!
# Morphisms of algebraic spaces locally of finite type

A morphism of algebraic spaces is *locally of finite type*, `Spaces.LocallyOfFiniteTypeSpace`, if it
is étale locally (`Spaces.EtaleLocal`) a morphism of schemes which is locally of finite type
(Stacks, Definition 67.23.1 (03XF)).

The property of morphisms of schemes is étale local on the source and on the target and stable under
postcomposition with open immersions. So being locally of finite type may be tested on any étale
chart, agrees with the notion for schemes and for morphisms representable by schemes, and is stable
under composition and base change. It may also be tested after composition with an étale atlas of
the source, and after base change to an étale atlas of the target.

As for `Spaces.EtaleLocal`, the predicate is defined for all morphisms of presheaves on schemes, and
the results that need a chart of a presheaf ask only for an étale atlas.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFiniteTypeSpace`: the property.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFiniteTypeSpace.iff_forall_square` and
  `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFiniteTypeSpace.iff_of_etaleAtlas`: tests on étale
  charts.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFiniteTypeSpace.yoneda_map_iff` and
  `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFiniteTypeSpace.iff_presheaf`: agreement with schemes
  and with morphisms representable by schemes.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFiniteTypeSpace.comp` and
  `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFiniteTypeSpace.of_isPullback`: stability under
  composition and base change.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFiniteTypeSpace.iff_comp_of_etaleAtlas` and
  `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFiniteTypeSpace.iff_pullback_snd_of_etaleAtlas`:
  locality on the source and on the target.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyOfFiniteTypeSpace.of_comp`: cancellation.

## References

* [Stacks Project, Definition 67.23.1](https://stacks.math.columbia.edu/tag/03XF)
* [Stacks Project, Lemma 67.23.2](https://stacks.math.columbia.edu/tag/03XG)
* [Stacks Project, Lemma 67.23.3](https://stacks.math.columbia.edu/tag/03XH)
* [Stacks Project, Lemma 67.23.6](https://stacks.math.columbia.edu/tag/0462)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-- A morphism of algebraic spaces is *locally of finite type* if it is étale locally a morphism of
schemes which is locally of finite type (Stacks, Definition 67.23.1 (03XF)). -/
@[stacks 03XF]
def LocallyOfFiniteTypeSpace : MorphismProperty SchemePresheaf.{u} :=
  EtaleLocal @LocallyOfFiniteType

/-- Unfolds `LocallyOfFiniteTypeSpace` to `EtaleLocal`. -/
theorem locallyOfFiniteTypeSpace_def :
    LocallyOfFiniteTypeSpace.{u} = EtaleLocal @LocallyOfFiniteType :=
  (rfl)

namespace LocallyOfFiniteTypeSpace

/-- Being locally of finite type may be tested on any étale chart: for a morphism `f : F ⟶ G` of
algebraic spaces, it means that `h` is locally of finite type for every square `a ≫ f = h ≫ b` with
`a` and `b` étale morphisms from schemes. -/
theorem iff_forall_square (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G} :
    LocallyOfFiniteTypeSpace f ↔
      ∀ ⦃U V : Scheme.{u}⦄ (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V),
        MorphismProperty.presheaf @Etale a → MorphismProperty.presheaf @Etale b →
          a ≫ f = yoneda.map h ≫ b → LocallyOfFiniteType h :=
  EtaleLocal.iff_forall_square hF hG

/-- Being locally of finite type may be tested on a single square `a ≫ f = h ≫ b` with `a` an étale
atlas and `b` étale. In particular it may be tested, for a morphism to a scheme, on its composite
with an étale atlas. -/
theorem iff_of_etaleAtlas {f : F ⟶ G} {U V : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    {b : yoneda.obj V ⟶ G} {h : U ⟶ V} (ha : EtaleAtlas a)
    (hb : MorphismProperty.presheaf @Etale b) (w : a ≫ f = yoneda.map h ≫ b) :
    LocallyOfFiniteTypeSpace f ↔ LocallyOfFiniteType h :=
  EtaleLocal.iff_of_etaleAtlas ha hb w

/-- **Agreement with schemes.** A morphism of schemes is locally of finite type as a morphism of
algebraic spaces exactly when it is locally of finite type. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    LocallyOfFiniteTypeSpace (yoneda.map f) ↔ LocallyOfFiniteType f :=
  EtaleLocal.yoneda_map_iff

/-- **Agreement on representable morphisms.** A morphism to an algebraic space which is
representable by schemes is locally of finite type exactly when its base changes to schemes are
locally of finite type. -/
theorem iff_presheaf (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G}
    (hf : yoneda.relativelyRepresentable f) :
    LocallyOfFiniteTypeSpace f ↔ MorphismProperty.presheaf @LocallyOfFiniteType f :=
  EtaleLocal.iff_presheaf hG hf

/-- **Composites** of morphisms which are locally of finite type are locally of finite type (Stacks,
Lemma 67.23.2 (03XG)). -/
@[stacks 03XG]
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : LocallyOfFiniteTypeSpace f)
    (hg : LocallyOfFiniteTypeSpace g) :
    LocallyOfFiniteTypeSpace (f ≫ g) :=
  have : IsStableUnderComposition @LocallyOfFiniteType.{u} :=
    IsMultiplicative.toIsStableUnderComposition
  EtaleLocal.comp hf hg

/-- Morphisms locally of finite type are stable under composition. -/
instance isStableUnderComposition : LocallyOfFiniteTypeSpace.{u}.IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ hf.comp hg⟩

/-- Being locally of finite type is invariant under isomorphism. -/
instance respectsIso : LocallyOfFiniteTypeSpace.{u}.RespectsIso :=
  EtaleLocal.respectsIso _

/-- The identity of an algebraic space is locally of finite type. -/
theorem id (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) :
    LocallyOfFiniteTypeSpace (𝟙 F) :=
  have : ContainsIdentities @LocallyOfFiniteType.{u} :=
    IsMultiplicative.toContainsIdentities
  EtaleLocal.id hF

/-- **Base changes** of morphisms which are locally of finite type are locally of finite type
(Stacks, Lemma 67.23.3 (03XH)). -/
@[stacks 03XH]
theorem of_isPullback {E : SchemePresheaf.{u}} {fst : E ⟶ F} {snd : E ⟶ G} {f : F ⟶ H} {g : G ⟶ H}
    (sq : IsPullback fst snd f g)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c)
    (hf : LocallyOfFiniteTypeSpace f) :
    LocallyOfFiniteTypeSpace snd :=
  EtaleLocal.of_isPullback sq hG hf

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is locally of finite type, so is
the second projection `F ×_H G ⟶ G` for every `g : G ⟶ H` from an algebraic space. -/
theorem pullback_snd {f : F ⟶ H} (hf : LocallyOfFiniteTypeSpace f)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (g : G ⟶ H) :
    LocallyOfFiniteTypeSpace (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hG

/-- **Locality on the source.** Being locally of finite type may be tested after composition with an
étale atlas of the source. -/
theorem iff_comp_of_etaleAtlas {f : F ⟶ G} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : EtaleAtlas a) :
    LocallyOfFiniteTypeSpace f ↔ LocallyOfFiniteTypeSpace (a ≫ f) :=
  EtaleLocal.iff_comp_of_etaleAtlas ha

/-- **Locality on the target.** Being locally of finite type may be tested after base change to an
étale atlas of the target. -/
theorem iff_pullback_snd_of_etaleAtlas {f : F ⟶ G} {V : Scheme.{u}} {b : yoneda.obj V ⟶ G}
    (hb : EtaleAtlas b) :
    LocallyOfFiniteTypeSpace f ↔ LocallyOfFiniteTypeSpace (pullback.snd f b) :=
  EtaleLocal.iff_pullback_snd_of_etaleAtlas hb

/-- If `f ≫ g` is locally of finite type, then so is `f` (Stacks, Lemma 67.23.6 (0462)). Only `G`
needs an étale atlas. -/
@[stacks 0462]
theorem of_comp (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G}
    {g : G ⟶ H} (hfg : LocallyOfFiniteTypeSpace (f ≫ g)) : LocallyOfFiniteTypeSpace f :=
  EtaleLocal.of_comp_top hG hfg

end LocallyOfFiniteTypeSpace

namespace AlgSpace

/-- Morphisms of algebraic spaces locally of finite type are stable under base change. -/
instance locallyOfFiniteTypeSpace_isStableUnderBaseChange :
    (LocallyOfFiniteTypeSpace.inverseImage toPresheaf.{u}).IsStableUnderBaseChange :=
  etaleLocal_isStableUnderBaseChange _

/-- Morphisms of algebraic spaces locally of finite type are stable under composition and contain
the identities. -/
instance locallyOfFiniteTypeSpace_isMultiplicative :
    (LocallyOfFiniteTypeSpace.inverseImage toPresheaf.{u}).IsMultiplicative :=
  etaleLocal_isMultiplicative _

/-- If a composite `f ≫ g` of morphisms of algebraic spaces is locally of finite type, so is
`f`. -/
instance locallyOfFiniteTypeSpace_hasOfPostcompProperty_top :
    (LocallyOfFiniteTypeSpace.inverseImage toPresheaf.{u}).HasOfPostcompProperty ⊤ :=
  etaleLocal_hasOfPostcompProperty_top _

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
