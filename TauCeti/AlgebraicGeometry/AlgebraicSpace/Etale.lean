/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Smooth

/-!
# Étale morphisms of algebraic spaces

A morphism of algebraic spaces is *étale*, `Spaces.IsEtaleSpace`, if it is étale locally
(`Spaces.EtaleLocal`) a morphism of schemes which is étale (Stacks, Definition 66.16.2 (03FR)).

The property of morphisms of schemes is étale local on the source and on the target and stable under
postcomposition with open immersions. So being étale may be tested on any étale chart, agrees with
the notion for schemes and for morphisms representable by schemes, and is stable under composition
and base change. It may also be tested after composition with an étale atlas of the source, and
after base change to an étale atlas of the target.

As for `Spaces.EtaleLocal`, the predicate is defined for all morphisms of presheaves on schemes, and
the results that need a chart of a presheaf ask only for an étale atlas.

The name has the prefix `Is` to keep it apart from Mathlib's `TopCat.Presheaf.EtaleSpace`, the étalé
space of a presheaf.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.IsEtaleSpace`: the property.
* `TauCeti.AlgebraicGeometry.Spaces.IsEtaleSpace.iff_forall_square` and
  `TauCeti.AlgebraicGeometry.Spaces.IsEtaleSpace.iff_of_etaleAtlas`: tests on étale charts.
* `TauCeti.AlgebraicGeometry.Spaces.IsEtaleSpace.yoneda_map_iff` and
  `TauCeti.AlgebraicGeometry.Spaces.IsEtaleSpace.iff_presheaf`: agreement with schemes and with
  morphisms representable by schemes.
* `TauCeti.AlgebraicGeometry.Spaces.IsEtaleSpace.comp` and
  `TauCeti.AlgebraicGeometry.Spaces.IsEtaleSpace.of_isPullback`: stability under composition and
  base change.
* `TauCeti.AlgebraicGeometry.Spaces.IsEtaleSpace.iff_comp_of_etaleAtlas` and
  `TauCeti.AlgebraicGeometry.Spaces.IsEtaleSpace.iff_pullback_snd_of_etaleAtlas`: locality on the
  source and on the target.
* `TauCeti.AlgebraicGeometry.Spaces.IsEtaleSpace.smoothSpace`: étale morphisms are smooth.
* `TauCeti.AlgebraicGeometry.Spaces.IsEtaleSpace.of_comp`: `f` is étale if `f ≫ g` and `g` are.

## References

* [Stacks Project, Definition 66.16.2](https://stacks.math.columbia.edu/tag/03FR)
* [Stacks Project, Lemma 66.16.4](https://stacks.math.columbia.edu/tag/03FT)
* [Stacks Project, Lemma 66.16.5](https://stacks.math.columbia.edu/tag/03FU)
* [Stacks Project, Lemma 66.16.6](https://stacks.math.columbia.edu/tag/03FV)
* [Stacks Project, Lemma 67.39.6](https://stacks.math.columbia.edu/tag/04XX)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-- A morphism of algebraic spaces is *étale* if it is étale locally a morphism of schemes which is
étale (Stacks, Definition 66.16.2 (03FR)). -/
@[stacks 03FR]
def IsEtaleSpace : MorphismProperty SchemePresheaf.{u} :=
  EtaleLocal @Etale

/-- Unfolds `IsEtaleSpace` to `EtaleLocal`. -/
theorem isEtaleSpace_def : IsEtaleSpace.{u} = EtaleLocal @Etale :=
  (rfl)

namespace IsEtaleSpace

/-- Being étale may be tested on any étale chart: for a morphism `f : F ⟶ G` of algebraic spaces, it
means that `h` is étale for every square `a ≫ f = h ≫ b` with `a` and `b` étale morphisms from
schemes. -/
theorem iff_forall_square (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G} :
    IsEtaleSpace f ↔
      ∀ ⦃U V : Scheme.{u}⦄ (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V),
        MorphismProperty.presheaf @Etale a → MorphismProperty.presheaf @Etale b →
          a ≫ f = yoneda.map h ≫ b → Etale h :=
  EtaleLocal.iff_forall_square hF hG

/-- Being étale may be tested on a single square `a ≫ f = h ≫ b` with `a` an étale atlas and `b`
étale. In particular it may be tested, for a morphism to a scheme, on its composite with an étale
atlas. -/
theorem iff_of_etaleAtlas {f : F ⟶ G} {U V : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    {b : yoneda.obj V ⟶ G} {h : U ⟶ V} (ha : EtaleAtlas a)
    (hb : MorphismProperty.presheaf @Etale b) (w : a ≫ f = yoneda.map h ≫ b) :
    IsEtaleSpace f ↔ Etale h :=
  EtaleLocal.iff_of_etaleAtlas ha hb w

/-- **Agreement with schemes.** A morphism of schemes is étale as a morphism of algebraic spaces
exactly when it is étale. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    IsEtaleSpace (yoneda.map f) ↔ Etale f :=
  EtaleLocal.yoneda_map_iff

/-- **Agreement on representable morphisms.** A morphism to an algebraic space which is
representable by schemes is étale exactly when its base changes to schemes are étale. -/
theorem iff_presheaf (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G}
    (hf : yoneda.relativelyRepresentable f) :
    IsEtaleSpace f ↔ MorphismProperty.presheaf @Etale f :=
  EtaleLocal.iff_presheaf hG hf

/-- **Composites** of morphisms which are étale are étale (Stacks, Lemma 66.16.4 (03FT)). -/
@[stacks 03FT]
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : IsEtaleSpace f) (hg : IsEtaleSpace g) :
    IsEtaleSpace (f ≫ g) :=
  have : IsStableUnderComposition @Etale.{u} := IsMultiplicative.toIsStableUnderComposition
  EtaleLocal.comp hf hg

/-- Étale morphisms are stable under composition. -/
instance isStableUnderComposition : IsEtaleSpace.{u}.IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ hf.comp hg⟩

/-- Being étale is invariant under isomorphism. -/
instance respectsIso : IsEtaleSpace.{u}.RespectsIso :=
  EtaleLocal.respectsIso _

/-- The identity of an algebraic space is étale. -/
theorem id (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) : IsEtaleSpace (𝟙 F) :=
  have : ContainsIdentities @Etale.{u} := IsMultiplicative.toContainsIdentities
  EtaleLocal.id hF

/-- **Base changes** of morphisms which are étale are étale (Stacks, Lemma 66.16.5 (03FU)). -/
@[stacks 03FU]
theorem of_isPullback {E : SchemePresheaf.{u}} {fst : E ⟶ F} {snd : E ⟶ G} {f : F ⟶ H} {g : G ⟶ H}
    (sq : IsPullback fst snd f g)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (hf : IsEtaleSpace f) :
    IsEtaleSpace snd :=
  EtaleLocal.of_isPullback sq hG hf

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is étale, so is the second
projection `F ×_H G ⟶ G` for every `g : G ⟶ H` from an algebraic space. -/
theorem pullback_snd {f : F ⟶ H} (hf : IsEtaleSpace f)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (g : G ⟶ H) :
    IsEtaleSpace (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hG

/-- **Locality on the source.** Being étale may be tested after composition with an étale atlas of
the source. -/
theorem iff_comp_of_etaleAtlas {f : F ⟶ G} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : EtaleAtlas a) : IsEtaleSpace f ↔ IsEtaleSpace (a ≫ f) :=
  EtaleLocal.iff_comp_of_etaleAtlas ha

/-- **Locality on the target.** Being étale may be tested after base change to an étale atlas of the
target. -/
theorem iff_pullback_snd_of_etaleAtlas {f : F ⟶ G} {V : Scheme.{u}} {b : yoneda.obj V ⟶ G}
    (hb : EtaleAtlas b) : IsEtaleSpace f ↔ IsEtaleSpace (pullback.snd f b) :=
  EtaleLocal.iff_pullback_snd_of_etaleAtlas hb

/-- A morphism from a scheme to an algebraic space which is representable by étale morphisms of
schemes, for instance an étale atlas, is étale. -/
theorem of_etale {V : Scheme.{u}} {b : yoneda.obj V ⟶ G}
    (hb : MorphismProperty.presheaf @Etale b) : IsEtaleSpace b :=
  have : ContainsIdentities @Etale.{u} := IsMultiplicative.toContainsIdentities
  EtaleLocal.of_etale hb

/-- Étale morphisms of algebraic spaces are smooth (Stacks, Lemma 67.39.6 (04XX)). -/
@[stacks 04XX]
theorem smoothSpace {f : F ⟶ G} (hf : IsEtaleSpace f) : SmoothSpace f :=
  smoothSpace_def ▸ EtaleLocal.mono (P := @Etale) (Q := @Smooth)
    (fun _ _ g (_ : Etale g) ↦ (inferInstance : Smooth g)) _ hf

/-- Étale morphisms of algebraic spaces are locally of finite type. -/
theorem locallyOfFiniteTypeSpace {f : F ⟶ G} (hf : IsEtaleSpace f) : LocallyOfFiniteTypeSpace f :=
  hf.smoothSpace.locallyOfFiniteTypeSpace

/-- If `f ≫ g` and `g` are étale morphisms of algebraic spaces, then so is `f` (Stacks, Lemma
66.16.6 (03FV)). -/
@[stacks 03FV]
theorem of_comp (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    {f : F ⟶ G} {g : G ⟶ H} (hfg : IsEtaleSpace (f ≫ g)) (hg : IsEtaleSpace g) : IsEtaleSpace f :=
  EtaleLocal.of_comp (P := @Etale) (Q := @Etale) hF hfg hg

end IsEtaleSpace

namespace AlgSpace

/-- Étale morphisms of algebraic spaces are stable under base change. -/
instance isEtaleSpace_isStableUnderBaseChange :
    (IsEtaleSpace.inverseImage toPresheaf.{u}).IsStableUnderBaseChange :=
  etaleLocal_isStableUnderBaseChange _

/-- Étale morphisms of algebraic spaces are stable under composition and contain the identities. -/
instance isEtaleSpace_isMultiplicative :
    (IsEtaleSpace.inverseImage toPresheaf.{u}).IsMultiplicative :=
  etaleLocal_isMultiplicative _

/-- A morphism between algebraic spaces étale over a third one is étale. -/
instance isEtaleSpace_hasOfPostcompProperty :
    (IsEtaleSpace.inverseImage toPresheaf.{u}).HasOfPostcompProperty
      (IsEtaleSpace.inverseImage toPresheaf.{u}) where
  of_postcomp {F _ _} _ _ hg hfg := .of_comp F.property.exists_etaleAtlas hfg hg

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
