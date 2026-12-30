/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.FinitePresentation
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Flat
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Basic

/-!
# Smooth morphisms of algebraic spaces

A morphism of algebraic spaces is *smooth*, `Spaces.SmoothSpace`, if it is étale locally
(`Spaces.EtaleLocal`) a morphism of schemes which is smooth (Stacks, Definition 67.37.1 (03ZC)).

The property of morphisms of schemes is étale local on the source and on the target and stable under
postcomposition with open immersions. So being smooth may be tested on any étale chart, agrees with
the notion for schemes and for morphisms representable by schemes, and is stable under composition
and base change. It may also be tested after composition with an étale atlas of the source, and
after base change to an étale atlas of the target.

As for `Spaces.EtaleLocal`, the predicate is defined for all morphisms of presheaves on schemes, and
the results that need a chart of a presheaf ask only for an étale atlas.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace`: the property.
* `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace.iff_forall_square` and
  `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace.iff_of_etaleAtlas`: tests on étale charts.
* `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace.yoneda_map_iff` and
  `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace.iff_presheaf`: agreement with schemes and with
  morphisms representable by schemes.
* `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace.comp` and
  `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace.of_isPullback`: stability under composition and base
  change.
* `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace.iff_comp_of_etaleAtlas` and
  `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace.iff_pullback_snd_of_etaleAtlas`: locality on the
  source and on the target.
* `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace.flatSpace` and
  `TauCeti.AlgebraicGeometry.Spaces.SmoothSpace.locallyOfFinitePresentationSpace`: smooth morphisms
  are flat and locally of finite presentation.

## References

* [Stacks Project, Definition 67.37.1](https://stacks.math.columbia.edu/tag/03ZC)
* [Stacks Project, Lemma 67.37.2](https://stacks.math.columbia.edu/tag/03ZD)
* [Stacks Project, Lemma 67.37.3](https://stacks.math.columbia.edu/tag/03ZE)
* [Stacks Project, Lemma 67.37.5](https://stacks.math.columbia.edu/tag/04AJ)
* [Stacks Project, Lemma 67.37.7](https://stacks.math.columbia.edu/tag/04TA)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-- A morphism of algebraic spaces is *smooth* if it is étale locally a morphism of schemes which is
smooth (Stacks, Definition 67.37.1 (03ZC)). -/
@[stacks 03ZC]
def SmoothSpace : MorphismProperty SchemePresheaf.{u} :=
  EtaleLocal @Smooth

/-- Unfolds `SmoothSpace` to `EtaleLocal`. -/
theorem smoothSpace_def : SmoothSpace.{u} = EtaleLocal @Smooth :=
  (rfl)

namespace SmoothSpace

/-- Being smooth may be tested on any étale chart: for a morphism `f : F ⟶ G` of algebraic spaces,
it means that `h` is smooth for every square `a ≫ f = h ≫ b` with `a` and `b` étale morphisms from
schemes. -/
theorem iff_forall_square (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G} :
    SmoothSpace f ↔
      ∀ ⦃U V : Scheme.{u}⦄ (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V),
        MorphismProperty.presheaf @Etale a → MorphismProperty.presheaf @Etale b →
          a ≫ f = yoneda.map h ≫ b → Smooth h :=
  EtaleLocal.iff_forall_square hF hG

/-- Being smooth may be tested on a single square `a ≫ f = h ≫ b` with `a` an étale atlas and `b`
étale. In particular it may be tested, for a morphism to a scheme, on its composite with an étale
atlas. -/
theorem iff_of_etaleAtlas {f : F ⟶ G} {U V : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    {b : yoneda.obj V ⟶ G} {h : U ⟶ V} (ha : EtaleAtlas a)
    (hb : MorphismProperty.presheaf @Etale b) (w : a ≫ f = yoneda.map h ≫ b) :
    SmoothSpace f ↔ Smooth h :=
  EtaleLocal.iff_of_etaleAtlas ha hb w

/-- **Agreement with schemes.** A morphism of schemes is smooth as a morphism of algebraic spaces
exactly when it is smooth. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    SmoothSpace (yoneda.map f) ↔ Smooth f :=
  EtaleLocal.yoneda_map_iff

/-- **Agreement on representable morphisms.** A morphism to an algebraic space which is
representable by schemes is smooth exactly when its base changes to schemes are smooth. -/
theorem iff_presheaf (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G}
    (hf : yoneda.relativelyRepresentable f) :
    SmoothSpace f ↔ MorphismProperty.presheaf @Smooth f :=
  EtaleLocal.iff_presheaf hG hf

/-- **Composites** of morphisms which are smooth are smooth (Stacks, Lemma 67.37.2 (03ZD)). -/
@[stacks 03ZD]
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : SmoothSpace f) (hg : SmoothSpace g) :
    SmoothSpace (f ≫ g) :=
  have : IsStableUnderComposition @Smooth.{u} := IsMultiplicative.toIsStableUnderComposition
  EtaleLocal.comp hf hg

/-- Smooth morphisms are stable under composition. -/
instance isStableUnderComposition : SmoothSpace.{u}.IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ hf.comp hg⟩

/-- Being smooth is invariant under isomorphism. -/
instance respectsIso : SmoothSpace.{u}.RespectsIso :=
  EtaleLocal.respectsIso _

/-- The identity of an algebraic space is smooth. -/
theorem id (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) : SmoothSpace (𝟙 F) :=
  have : ContainsIdentities @Smooth.{u} := IsMultiplicative.toContainsIdentities
  EtaleLocal.id hF

/-- **Base changes** of morphisms which are smooth are smooth (Stacks, Lemma 67.37.3 (03ZE)). -/
@[stacks 03ZE]
theorem of_isPullback {E : SchemePresheaf.{u}} {fst : E ⟶ F} {snd : E ⟶ G} {f : F ⟶ H} {g : G ⟶ H}
    (sq : IsPullback fst snd f g)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (hf : SmoothSpace f) :
    SmoothSpace snd :=
  EtaleLocal.of_isPullback sq hG hf

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is smooth, so is the second
projection `F ×_H G ⟶ G` for every `g : G ⟶ H` from an algebraic space. -/
theorem pullback_snd {f : F ⟶ H} (hf : SmoothSpace f)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (g : G ⟶ H) :
    SmoothSpace (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hG

/-- **Locality on the source.** Being smooth may be tested after composition with an étale atlas of
the source. -/
theorem iff_comp_of_etaleAtlas {f : F ⟶ G} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : EtaleAtlas a) : SmoothSpace f ↔ SmoothSpace (a ≫ f) :=
  EtaleLocal.iff_comp_of_etaleAtlas ha

/-- **Locality on the target.** Being smooth may be tested after base change to an étale atlas of
the target. -/
theorem iff_pullback_snd_of_etaleAtlas {f : F ⟶ G} {V : Scheme.{u}} {b : yoneda.obj V ⟶ G}
    (hb : EtaleAtlas b) : SmoothSpace f ↔ SmoothSpace (pullback.snd f b) :=
  EtaleLocal.iff_pullback_snd_of_etaleAtlas hb

/-- Smooth morphisms of algebraic spaces are flat (Stacks, Lemma 67.37.7 (04TA)). -/
@[stacks 04TA]
theorem flatSpace {f : F ⟶ G} (hf : SmoothSpace f) : FlatSpace f :=
  flatSpace_def ▸ EtaleLocal.mono (P := @Smooth) (Q := @Flat)
    (fun _ _ g (_ : Smooth g) ↦ (inferInstance : Flat g)) _ hf

/-- Smooth morphisms of algebraic spaces are locally of finite presentation (Stacks, Lemma 67.37.5
(04AJ)). -/
@[stacks 04AJ]
theorem locallyOfFinitePresentationSpace {f : F ⟶ G} (hf : SmoothSpace f) :
    LocallyOfFinitePresentationSpace f :=
  locallyOfFinitePresentationSpace_def ▸ EtaleLocal.mono (P := @Smooth)
    (Q := @LocallyOfFinitePresentation)
    (fun _ _ g (_ : Smooth g) ↦ (inferInstance : LocallyOfFinitePresentation g)) _ hf

/-- Smooth morphisms of algebraic spaces are locally of finite type. -/
theorem locallyOfFiniteTypeSpace {f : F ⟶ G} (hf : SmoothSpace f) : LocallyOfFiniteTypeSpace f :=
  hf.locallyOfFinitePresentationSpace.locallyOfFiniteTypeSpace

end SmoothSpace

namespace AlgSpace

/-- Smooth morphisms of algebraic spaces are stable under base change. -/
instance smoothSpace_isStableUnderBaseChange :
    (SmoothSpace.inverseImage toPresheaf.{u}).IsStableUnderBaseChange :=
  etaleLocal_isStableUnderBaseChange _

/-- Smooth morphisms of algebraic spaces are stable under composition and contain the identities. -/
instance smoothSpace_isMultiplicative :
    (SmoothSpace.inverseImage toPresheaf.{u}).IsMultiplicative :=
  etaleLocal_isMultiplicative _

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
