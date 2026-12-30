/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.SchemeLocal
public import TauCeti.AlgebraicGeometry.Sites.Etale.Unramified

/-!
# Unramified morphisms of algebraic spaces

A morphism `f : F ⟶ G` of algebraic spaces is *unramified*, `Spaces.UnramifiedSpace f`, if it is
étale locally (`Spaces.EtaleLocal`) an unramified morphism of schemes, that is, one which is locally
of finite type and formally unramified (Stacks, Definition 67.38.1 (03ZH)).

This property of morphisms of schemes is étale local on the source and on the target and stable
under postcomposition with open immersions. So being unramified may be tested on any étale chart of
`f`, agrees with the notion for schemes, and is stable under composition and base change. If `f ≫ g`
is unramified, so is `f`. Étale morphisms are unramified, and so are monomorphisms locally of finite
type, for instance the diagonal of an algebraic space.

Unramified diagonals characterize the Deligne-Mumford stacks among the algebraic stacks.

As for `Spaces.EtaleLocal`, the predicate is defined for all morphisms of presheaves on schemes, and
the results that need a chart of a presheaf ask only for an étale atlas.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.UnramifiedSpace`: unramified morphisms of algebraic spaces.
* `TauCeti.AlgebraicGeometry.Spaces.UnramifiedSpace.iff_forall_square` and
  `TauCeti.AlgebraicGeometry.Spaces.UnramifiedSpace.iff_of_etaleAtlas`: tests on étale charts.
* `TauCeti.AlgebraicGeometry.Spaces.UnramifiedSpace.yoneda_map_iff`: agreement with schemes.
* `TauCeti.AlgebraicGeometry.Spaces.UnramifiedSpace.comp`,
  `TauCeti.AlgebraicGeometry.Spaces.UnramifiedSpace.of_isPullback`: stability under composition and
  base change.
* `TauCeti.AlgebraicGeometry.Spaces.UnramifiedSpace.of_comp`: cancellation.
* `TauCeti.AlgebraicGeometry.Spaces.UnramifiedSpace.of_etale`,
  `TauCeti.AlgebraicGeometry.Spaces.UnramifiedSpace.of_mono`: étale morphisms, and monomorphisms
  locally of finite type, are unramified.

## References

* [Stacks Project, Definition 67.38.1](https://stacks.math.columbia.edu/tag/03ZH)
* [Stacks Project, Lemma 67.38.3](https://stacks.math.columbia.edu/tag/03ZI)
* [Stacks Project, Lemma 67.38.4](https://stacks.math.columbia.edu/tag/03ZJ)
* [Stacks Project, Lemma 67.38.5](https://stacks.math.columbia.edu/tag/03ZK)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-- A morphism of algebraic spaces is *unramified* if it is étale locally a morphism of schemes
which is locally of finite type and formally unramified (Stacks, Definition 67.38.1 (03ZH)). -/
@[stacks 03ZH]
def UnramifiedSpace : MorphismProperty SchemePresheaf.{u} :=
  EtaleLocal @Unramified

/-- Unfolds `UnramifiedSpace` to `EtaleLocal`. -/
theorem unramifiedSpace_def : UnramifiedSpace.{u} = EtaleLocal @Unramified :=
  (rfl)

namespace UnramifiedSpace

/-- Being unramified may be tested on any étale chart: for a morphism `f : F ⟶ G` of algebraic
spaces, it means that `h` is unramified for every square `a ≫ f = h ≫ b` with `a` and `b` étale
morphisms from schemes. -/
theorem iff_forall_square (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G} :
    UnramifiedSpace f ↔
      ∀ ⦃U V : Scheme.{u}⦄ (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V),
        MorphismProperty.presheaf @Etale a → MorphismProperty.presheaf @Etale b →
          a ≫ f = yoneda.map h ≫ b → Unramified h :=
  EtaleLocal.iff_forall_square hF hG

/-- Being unramified may be tested on a single square `a ≫ f = h ≫ b` with `a` an étale atlas and
`b` étale. In particular a morphism to a scheme is unramified exactly when its composite with an
étale atlas is. -/
theorem iff_of_etaleAtlas {f : F ⟶ G} {U V : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    {b : yoneda.obj V ⟶ G} {h : U ⟶ V} (ha : EtaleAtlas a)
    (hb : MorphismProperty.presheaf @Etale b) (w : a ≫ f = yoneda.map h ≫ b) :
    UnramifiedSpace f ↔ Unramified h :=
  EtaleLocal.iff_of_etaleAtlas ha hb w

/-- **Agreement with schemes.** A morphism of schemes is unramified as a morphism of algebraic
spaces exactly when it is unramified. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    UnramifiedSpace (yoneda.map f) ↔ Unramified f :=
  EtaleLocal.yoneda_map_iff

/-- **Agreement on representable morphisms.** A morphism to an algebraic space which is
representable by schemes is unramified exactly when its base changes to schemes are unramified. -/
theorem iff_presheaf (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G}
    (hf : yoneda.relativelyRepresentable f) :
    UnramifiedSpace f ↔ MorphismProperty.presheaf @Unramified f :=
  EtaleLocal.iff_presheaf hG hf

/-- Unramified morphisms of algebraic spaces are locally of finite type. -/
theorem locallyOfFiniteTypeSpace {f : F ⟶ G} (hf : UnramifiedSpace f) :
    LocallyOfFiniteTypeSpace f :=
  locallyOfFiniteTypeSpace_def ▸ EtaleLocal.mono (P := @Unramified) (Q := @LocallyOfFiniteType)
    (fun _ _ g (_ : Unramified g) ↦ (inferInstance : LocallyOfFiniteType g)) _ hf

/-- **Composites** of unramified morphisms of algebraic spaces are unramified (Stacks, Lemma 67.38.3
(03ZI)). -/
@[stacks 03ZI]
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : UnramifiedSpace f) (hg : UnramifiedSpace g) :
    UnramifiedSpace (f ≫ g) :=
  EtaleLocal.comp hf hg

/-- Unramified morphisms of algebraic spaces are stable under composition. -/
instance isStableUnderComposition : UnramifiedSpace.{u}.IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ hf.comp hg⟩

/-- Being unramified is invariant under isomorphism. -/
instance respectsIso : UnramifiedSpace.{u}.RespectsIso :=
  EtaleLocal.respectsIso _

/-- The identity of an algebraic space is unramified. -/
theorem id (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a) :
    UnramifiedSpace (𝟙 F) :=
  have : ContainsIdentities @Unramified.{u} := IsMultiplicative.toContainsIdentities
  EtaleLocal.id hF

/-- **Base changes** of unramified morphisms of algebraic spaces are unramified (Stacks, Lemma
67.38.4 (03ZJ)). -/
@[stacks 03ZJ]
theorem of_isPullback {E : SchemePresheaf.{u}} {fst : E ⟶ F} {snd : E ⟶ G} {f : F ⟶ H} {g : G ⟶ H}
    (sq : IsPullback fst snd f g)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (hf : UnramifiedSpace f) :
    UnramifiedSpace snd :=
  EtaleLocal.of_isPullback sq hG hf

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is unramified, so is the second
projection `F ×_H G ⟶ G` for every `g : G ⟶ H` from an algebraic space. -/
theorem pullback_snd {f : F ⟶ H} (hf : UnramifiedSpace f)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (g : G ⟶ H) :
    UnramifiedSpace (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hG

/-- **Locality on the source.** Being unramified may be tested after composition with an étale atlas
of the source (Stacks, Lemma 67.38.5 (03ZK) (6)). -/
@[stacks 03ZK "(1) ⇔ (6)"]
theorem iff_comp_of_etaleAtlas {f : F ⟶ G} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : EtaleAtlas a) : UnramifiedSpace f ↔ UnramifiedSpace (a ≫ f) :=
  EtaleLocal.iff_comp_of_etaleAtlas ha

/-- **Locality on the target.** Being unramified may be tested after base change to an étale atlas
of the target (Stacks, Lemma 67.38.5 (03ZK) (5)). -/
@[stacks 03ZK "(1) ⇔ (5)"]
theorem iff_pullback_snd_of_etaleAtlas {f : F ⟶ G} {V : Scheme.{u}} {b : yoneda.obj V ⟶ G}
    (hb : EtaleAtlas b) : UnramifiedSpace f ↔ UnramifiedSpace (pullback.snd f b) :=
  EtaleLocal.iff_pullback_snd_of_etaleAtlas hb

/-- If `f ≫ g` is unramified, then so is `f`, for every morphism `g`. Only `G` needs an étale
atlas. -/
theorem of_comp (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G}
    {g : G ⟶ H} (hfg : UnramifiedSpace (f ≫ g)) : UnramifiedSpace f := by
  obtain ⟨U, W, a, c, h, ha, hc, w, _⟩ := EtaleLocal.iff_exists_square.1 hfg
  obtain ⟨V, b, hb⟩ := hG
  obtain ⟨U', p, k, hp, w'⟩ := ha.exists_commSq hb f
  -- `p ≫ h` is a chart of `f ≫ g`. It factors through `l : U' ⟶ W ×_H V`, a chart of `f`.
  have w₁ : yoneda.map (p ≫ h) ≫ c = yoneda.map k ≫ b ≫ g := by
    rw [Functor.map_comp, Category.assoc, ← w, ← reassoc_of% w']
  have hu : Unramified (p ≫ h) := EtaleLocal.prop (P := @Unramified) hfg hp.etale hc
    (by rw [w₁, Category.assoc, reassoc_of% w'])
  let l := hc.rep.lift' (p ≫ h) k w₁
  have hl : l ≫ hc.rep.fst' (b ≫ g) = p ≫ h := hc.rep.lift'_fst _ _ _
  have : Unramified (l ≫ hc.rep.fst' (b ≫ g)) := hl ▸ hu
  have : Etale (hc.rep.snd (b ≫ g)) := hc.property_snd _
  have : IsStableUnderComposition @Etale.{u} := IsMultiplicative.toIsStableUnderComposition
  have := relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
  refine EtaleLocal.iff_exists_square.2 ⟨U', _, _, yoneda.map (hc.rep.snd (b ≫ g)) ≫ b, l, hp,
    comp_mem _ _ _ (relative_map ‹Etale (hc.rep.snd (b ≫ g))›) hb.etale, ?_,
    .of_comp l (hc.rep.fst' (b ≫ g))⟩
  rw [w', ← Functor.map_comp_assoc, hc.rep.lift'_snd]

/-- **Étale morphisms** of algebraic spaces are unramified. -/
theorem of_etale {f : F ⟶ G} (hf : IsEtaleSpace f) : UnramifiedSpace f :=
  EtaleLocal.mono (P := @Etale) (Q := @Unramified)
    (fun _ _ g (_ : Etale g) ↦ (inferInstance : Unramified g)) _ (isEtaleSpace_def ▸ hf)

/-- **Monomorphisms locally of finite type** are unramified. -/
theorem of_mono {f : F ⟶ G} [Mono f] (hf : LocallyOfFiniteTypeSpace f) : UnramifiedSpace f := by
  obtain ⟨U, V, a, b, h, ha, hb, w, (hh : LocallyOfFiniteType h)⟩ :=
    EtaleLocal.iff_exists_square.1 (locallyOfFiniteTypeSpace_def ▸ hf)
  -- The projection `U ×_V U ⟶ U` is a monomorphism followed by an étale morphism, so it is
  -- unramified. Its section, the diagonal of `h`, is then an open immersion.
  obtain ⟨_, k, e, _, _, hk⟩ := ha.exists_mono_etale_comp_eq_snd w
  have : LocallyOfFiniteType (k ≫ e) := hk ▸ inferInstance
  have : LocallyOfFiniteType k := locallyOfFiniteType_of_comp k e
  have : Unramified (pullback.snd h h) := hk ▸ inferInstance
  have : IsOpenImmersion (pullback.diagonal h) :=
    (pullback.diagonal h).isOpenImmersion_of_comp_eq_id (pullback.diagonal_snd h)
  exact EtaleLocal.iff_exists_square.2 ⟨U, V, a, b, h, ha, hb, w, ⟨⟩⟩

end UnramifiedSpace

/-- The diagonal of an algebraic space is unramified. -/
theorem IsAlgebraicSpace.unramifiedSpace_diag (hF : IsAlgebraicSpace F) :
    UnramifiedSpace (diag F) :=
  .of_mono hF.locallyQuasiFiniteSpace_diag.locallyOfFiniteTypeSpace

/-- Being unramified is tested on schemes over the target. -/
instance IsTestedOnSchemes.unramifiedSpace : IsTestedOnSchemes UnramifiedSpace.{u} :=
  unramifiedSpace_def ▸ etaleLocal _

namespace AlgSpace

/-- Unramified morphisms of algebraic spaces are stable under base change. -/
instance unramifiedSpace_isStableUnderBaseChange :
    (UnramifiedSpace.inverseImage toPresheaf.{u}).IsStableUnderBaseChange :=
  etaleLocal_isStableUnderBaseChange _

/-- Unramified morphisms of algebraic spaces are stable under composition and contain the
identities. -/
instance unramifiedSpace_isMultiplicative :
    (UnramifiedSpace.inverseImage toPresheaf.{u}).IsMultiplicative :=
  etaleLocal_isMultiplicative _

/-- If a composite `f ≫ g` of morphisms of algebraic spaces is unramified, so is `f`. -/
instance unramifiedSpace_hasOfPostcompProperty :
    (UnramifiedSpace.inverseImage toPresheaf.{u}).HasOfPostcompProperty ⊤ where
  of_postcomp {_ G _} _ _ _ hfg := .of_comp G.property.exists_etaleAtlas hfg

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
