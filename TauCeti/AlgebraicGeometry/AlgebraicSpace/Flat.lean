/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleLocal

/-!
# Flat morphisms of algebraic spaces

A morphism of algebraic spaces is *flat*, `Spaces.FlatSpace`, if it is étale locally
(`Spaces.EtaleLocal`) a morphism of schemes which is flat (Stacks, Definition 67.30.1 (03ML)).

The property of morphisms of schemes is étale local on the source and on the target and stable under
postcomposition with open immersions. So being flat may be tested on any étale chart, agrees with
the notion for schemes and for morphisms representable by schemes, and is stable under composition
and base change. It may also be tested after composition with an étale atlas of the source, and
after base change to an étale atlas of the target.

As for `Spaces.EtaleLocal`, the predicate is defined for all morphisms of presheaves on schemes, and
the results that need a chart of a presheaf ask only for an étale atlas.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.FlatSpace`: the property.
* `TauCeti.AlgebraicGeometry.Spaces.FlatSpace.iff_forall_square` and
  `TauCeti.AlgebraicGeometry.Spaces.FlatSpace.iff_of_etaleAtlas`: tests on étale charts.
* `TauCeti.AlgebraicGeometry.Spaces.FlatSpace.of_isReduced_of_subsingleton`: every morphism to a
  reduced scheme with at most one point, for instance to the spectrum of a field, is flat.
* `TauCeti.AlgebraicGeometry.Spaces.FlatSpace.yoneda_map_iff` and
  `TauCeti.AlgebraicGeometry.Spaces.FlatSpace.iff_presheaf`: agreement with schemes and with
  morphisms representable by schemes.
* `TauCeti.AlgebraicGeometry.Spaces.FlatSpace.comp` and
  `TauCeti.AlgebraicGeometry.Spaces.FlatSpace.of_isPullback`: stability under composition and base
  change.
* `TauCeti.AlgebraicGeometry.Spaces.FlatSpace.iff_comp_of_etaleAtlas` and
  `TauCeti.AlgebraicGeometry.Spaces.FlatSpace.iff_pullback_snd_of_etaleAtlas`: locality on the
  source and on the target.

## References

* [Stacks Project, Definition 67.30.1](https://stacks.math.columbia.edu/tag/03ML)
* [Stacks Project, Lemma 67.30.3](https://stacks.math.columbia.edu/tag/03MN)
* [Stacks Project, Lemma 67.30.4](https://stacks.math.columbia.edu/tag/03MO)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-- A morphism of algebraic spaces is *flat* if it is étale locally a morphism of schemes which is
flat (Stacks, Definition 67.30.1 (03ML)). -/
@[stacks 03ML]
def FlatSpace : MorphismProperty SchemePresheaf.{u} :=
  EtaleLocal @Flat

/-- Unfolds `FlatSpace` to `EtaleLocal`. -/
theorem flatSpace_def : FlatSpace.{u} = EtaleLocal @Flat :=
  (rfl)

namespace FlatSpace

/-- Being flat may be tested on any étale chart: for a morphism `f : F ⟶ G` of algebraic spaces, it
means that `h` is flat for every square `a ≫ f = h ≫ b` with `a` and `b` étale morphisms from
schemes. -/
theorem iff_forall_square (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G} :
    FlatSpace f ↔
      ∀ ⦃U V : Scheme.{u}⦄ (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V),
        MorphismProperty.presheaf @Etale a → MorphismProperty.presheaf @Etale b →
          a ≫ f = yoneda.map h ≫ b → Flat h :=
  EtaleLocal.iff_forall_square hF hG

/-- Being flat may be tested on a single square `a ≫ f = h ≫ b` with `a` an étale atlas and `b`
étale. In particular it may be tested, for a morphism to a scheme, on its composite with an étale
atlas. -/
theorem iff_of_etaleAtlas {f : F ⟶ G} {U V : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    {b : yoneda.obj V ⟶ G} {h : U ⟶ V} (ha : EtaleAtlas a)
    (hb : MorphismProperty.presheaf @Etale b) (w : a ≫ f = yoneda.map h ≫ b) :
    FlatSpace f ↔ Flat h :=
  EtaleLocal.iff_of_etaleAtlas ha hb w

/-- Every morphism from an algebraic space to a reduced scheme with at most one point, for instance
to the spectrum of a field, is flat. -/
theorem of_isReduced_of_subsingleton (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    {S : Scheme.{u}} [IsReduced S] [Subsingleton S] (f : F ⟶ yoneda.obj S) : FlatSpace f := by
  obtain ⟨U, a, ha⟩ := hF
  obtain ⟨h, hh⟩ := yoneda.map_surjective (a ≫ f)
  refine (iff_of_etaleAtlas (h := h) ha (EtaleAtlas.of_isIso (𝟙 _)).etale (by simp [hh])).2 ?_
  cases isEmpty_or_nonempty S
  · have := Function.isEmpty h
    infer_instance
  · have : IrreducibleSpace S := { toNonempty := ‹_› }
    have : IsIntegral S := isIntegral_of_irreducibleSpace_of_isReduced S
    infer_instance

/-- **Agreement with schemes.** A morphism of schemes is flat as a morphism of algebraic spaces
exactly when it is flat. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    FlatSpace (yoneda.map f) ↔ Flat f :=
  EtaleLocal.yoneda_map_iff

/-- **Agreement on representable morphisms.** A morphism to an algebraic space which is
representable by schemes is flat exactly when its base changes to schemes are flat. -/
theorem iff_presheaf (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G}
    (hf : yoneda.relativelyRepresentable f) :
    FlatSpace f ↔ MorphismProperty.presheaf @Flat f :=
  EtaleLocal.iff_presheaf hG hf

/-- **Composites** of morphisms which are flat are flat (Stacks, Lemma 67.30.3 (03MN)). -/
@[stacks 03MN]
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : FlatSpace f) (hg : FlatSpace g) :
    FlatSpace (f ≫ g) :=
  have : IsStableUnderComposition @Flat.{u} := IsMultiplicative.toIsStableUnderComposition
  EtaleLocal.comp hf hg

/-- Flat morphisms are stable under composition. -/
instance isStableUnderComposition : FlatSpace.{u}.IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ hf.comp hg⟩

/-- Being flat is invariant under isomorphism. -/
instance respectsIso : FlatSpace.{u}.RespectsIso :=
  EtaleLocal.respectsIso _

/-- The identity of an algebraic space is flat. -/
theorem id (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) : FlatSpace (𝟙 F) :=
  have : ContainsIdentities @Flat.{u} := IsMultiplicative.toContainsIdentities
  EtaleLocal.id hF

/-- **Base changes** of morphisms which are flat are flat (Stacks, Lemma 67.30.4 (03MO)). -/
@[stacks 03MO]
theorem of_isPullback {E : SchemePresheaf.{u}} {fst : E ⟶ F} {snd : E ⟶ G} {f : F ⟶ H} {g : G ⟶ H}
    (sq : IsPullback fst snd f g)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (hf : FlatSpace f) :
    FlatSpace snd :=
  EtaleLocal.of_isPullback sq hG hf

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is flat, so is the second
projection `F ×_H G ⟶ G` for every `g : G ⟶ H` from an algebraic space. -/
theorem pullback_snd {f : F ⟶ H} (hf : FlatSpace f)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (g : G ⟶ H) :
    FlatSpace (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hG

/-- **Locality on the source.** Being flat may be tested after composition with an étale atlas of
the source. -/
theorem iff_comp_of_etaleAtlas {f : F ⟶ G} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : EtaleAtlas a) : FlatSpace f ↔ FlatSpace (a ≫ f) :=
  EtaleLocal.iff_comp_of_etaleAtlas ha

/-- **Locality on the target.** Being flat may be tested after base change to an étale atlas of the
target. -/
theorem iff_pullback_snd_of_etaleAtlas {f : F ⟶ G} {V : Scheme.{u}} {b : yoneda.obj V ⟶ G}
    (hb : EtaleAtlas b) : FlatSpace f ↔ FlatSpace (pullback.snd f b) :=
  EtaleLocal.iff_pullback_snd_of_etaleAtlas hb

end FlatSpace

namespace AlgSpace

/-- Flat morphisms of algebraic spaces are stable under base change. -/
instance flatSpace_isStableUnderBaseChange :
    (FlatSpace.inverseImage toPresheaf.{u}).IsStableUnderBaseChange :=
  etaleLocal_isStableUnderBaseChange _

/-- Flat morphisms of algebraic spaces are stable under composition and contain the identities. -/
instance flatSpace_isMultiplicative :
    (FlatSpace.inverseImage toPresheaf.{u}).IsMultiplicative :=
  etaleLocal_isMultiplicative _

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
