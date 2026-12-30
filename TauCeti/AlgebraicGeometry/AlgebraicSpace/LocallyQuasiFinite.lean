/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Etale
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Diagonal
import TauCeti.AlgebraicGeometry.Descent.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Locally quasi-finite morphisms of algebraic spaces

A morphism `f : F ⟶ G` of algebraic spaces is *locally quasi-finite*,
`Spaces.LocallyQuasiFiniteSpace f`, if it is étale locally (`Spaces.EtaleLocal`) a morphism of
schemes which is locally of finite type and locally quasi-finite (Stacks, Definition 67.27.1
(03XJ)). Mathlib's `LocallyQuasiFinite` does not include being locally of finite type, while the
Stacks Project's notion does, so both are asked for.

These two properties of morphisms of schemes are étale local on the source and on the target and
stable under postcomposition with open immersions. So being locally quasi-finite may be tested on
any étale chart of `f`, agrees with the notion for schemes, and is stable under composition and base
change. Étale morphisms are locally quasi-finite, and so are monomorphisms locally of finite type,
for instance the diagonal of an algebraic space.

As for `Spaces.EtaleLocal`, the predicate is defined for all morphisms of presheaves on schemes, and
the results that need a chart of a presheaf ask only for an étale atlas.

## Main declarations

* `TauCeti.AlgebraicGeometry.Spaces.LocallyQuasiFiniteSpace`: locally quasi-finite morphisms of
  algebraic spaces.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyQuasiFiniteSpace.iff_forall_square` and
  `TauCeti.AlgebraicGeometry.Spaces.LocallyQuasiFiniteSpace.iff_of_etaleAtlas`: tests on étale
  charts.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyQuasiFiniteSpace.yoneda_map_iff`: agreement with
  schemes.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyQuasiFiniteSpace.comp`,
  `TauCeti.AlgebraicGeometry.Spaces.LocallyQuasiFiniteSpace.of_isPullback`: stability under
  composition and base change.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyQuasiFiniteSpace.of_etale`: étale morphisms are locally
  quasi-finite.
* `TauCeti.AlgebraicGeometry.Spaces.LocallyQuasiFiniteSpace.of_mono`: monomorphisms locally of
  finite type are locally quasi-finite.
* `TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.exists_mono_etale_comp_eq_snd`: the self-pullback of
  a chart of a monomorphism.

## References

* [Stacks Project, Definition 67.27.1](https://stacks.math.columbia.edu/tag/03XJ)
* [Stacks Project, Lemma 67.27.3](https://stacks.math.columbia.edu/tag/03XK)
* [Stacks Project, Lemma 67.27.4](https://stacks.math.columbia.edu/tag/03XL)
* [Stacks Project, Lemma 67.39.5](https://stacks.math.columbia.edu/tag/03XU)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

variable {F G H : SchemePresheaf.{u}}

/-- Let `a ≫ f = h ≫ b` be a square with `f` a monomorphism, `a` an étale atlas from a scheme `U`
and `h : U ⟶ V` a morphism of schemes. Then the projection `U ×_V U ⟶ U` is a monomorphism followed
by an étale morphism, through the scheme `U ×_F U`. -/
theorem EtaleAtlas.exists_mono_etale_comp_eq_snd {f : F ⟶ G} [Mono f] {U V : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} {b : yoneda.obj V ⟶ G} {h : U ⟶ V} (ha : EtaleAtlas a)
    (w : a ≫ f = yoneda.map h ≫ b) :
    ∃ (R : Scheme.{u}) (k : pullback h h ⟶ R) (e : R ⟶ U),
      Mono k ∧ Etale e ∧ k ≫ e = pullback.snd h h := by
  have hr := ha.relativelyRepresentable
  have hpq : yoneda.map (pullback.fst h h) ≫ a = yoneda.map (pullback.snd h h) ≫ a := by
    rw [← cancel_mono f, Category.assoc, Category.assoc, w, ← Functor.map_comp_assoc,
      pullback.condition, Functor.map_comp_assoc]
  -- The comparison `k : U ×_V U ⟶ U ×_F U` is compatible with both projections to `U`.
  have hk₁ := hr.lift'_fst (pullback.fst h h) (pullback.snd h h) hpq
  have hk₂ := hr.lift'_snd (pullback.fst h h) (pullback.snd h h) hpq
  exact ⟨_, hr.lift' (pullback.fst h h) (pullback.snd h h) hpq, hr.snd a, ⟨fun x y hxy ↦
    pullback.hom_ext (by rw [← hk₁, reassoc_of% hxy]) (by rw [← hk₂, reassoc_of% hxy])⟩,
    ha.etale_snd a, hk₂⟩

/-- A morphism of algebraic spaces is *locally quasi-finite* if it is étale locally a morphism of
schemes which is locally of finite type and locally quasi-finite (Stacks, Definition 67.27.1
(03XJ)). -/
@[stacks 03XJ]
def LocallyQuasiFiniteSpace : MorphismProperty SchemePresheaf.{u} :=
  EtaleLocal (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite)

/-- Unfolds `LocallyQuasiFiniteSpace` to `EtaleLocal`. -/
theorem locallyQuasiFiniteSpace_def :
    LocallyQuasiFiniteSpace.{u} = EtaleLocal (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite) :=
  (rfl)

namespace LocallyQuasiFiniteSpace

/-- A morphism of algebraic spaces is locally quasi-finite exactly when it is locally of finite type
and étale locally a morphism of schemes locally quasi-finite in the sense of Mathlib. -/
theorem iff_locallyOfFiniteTypeSpace_and_etaleLocal {f : F ⟶ G} :
    LocallyQuasiFiniteSpace f ↔
      LocallyOfFiniteTypeSpace f ∧ EtaleLocal @LocallyQuasiFinite f :=
  locallyOfFiniteTypeSpace_def ▸ EtaleLocal.inf_iff

/-- Locally quasi-finite morphisms of algebraic spaces are locally of finite type. -/
theorem locallyOfFiniteTypeSpace {f : F ⟶ G} (hf : LocallyQuasiFiniteSpace f) :
    LocallyOfFiniteTypeSpace f :=
  (iff_locallyOfFiniteTypeSpace_and_etaleLocal.1 hf).1

/-- Being locally quasi-finite may be tested on any étale chart: for a morphism `f : F ⟶ G` of
algebraic spaces, it means that `h` is locally of finite type and locally quasi-finite for every
square `a ≫ f = h ≫ b` with `a` and `b` étale morphisms from schemes. -/
theorem iff_forall_square (hF : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F), EtaleAtlas a)
    (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G} :
    LocallyQuasiFiniteSpace f ↔
      ∀ ⦃U V : Scheme.{u}⦄ (a : yoneda.obj U ⟶ F) (b : yoneda.obj V ⟶ G) (h : U ⟶ V),
        MorphismProperty.presheaf @Etale a → MorphismProperty.presheaf @Etale b →
          a ≫ f = yoneda.map h ≫ b → LocallyOfFiniteType h ∧ LocallyQuasiFinite h :=
  EtaleLocal.iff_forall_square hF hG

/-- Being locally quasi-finite may be tested on a single square `a ≫ f = h ≫ b` with `a` an étale
atlas and `b` étale. In particular a morphism to a scheme is locally quasi-finite exactly when its
composite with an étale atlas is. -/
theorem iff_of_etaleAtlas {f : F ⟶ G} {U V : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    {b : yoneda.obj V ⟶ G} {h : U ⟶ V} (ha : EtaleAtlas a)
    (hb : MorphismProperty.presheaf @Etale b) (w : a ≫ f = yoneda.map h ≫ b) :
    LocallyQuasiFiniteSpace f ↔ LocallyOfFiniteType h ∧ LocallyQuasiFinite h :=
  EtaleLocal.iff_of_etaleAtlas ha hb w

/-- **Agreement with schemes.** A morphism of schemes is locally quasi-finite as a morphism of
algebraic spaces exactly when it is locally of finite type and locally quasi-finite. -/
@[simp]
theorem yoneda_map_iff {X Y : Scheme.{u}} {f : X ⟶ Y} :
    LocallyQuasiFiniteSpace (yoneda.map f) ↔ LocallyOfFiniteType f ∧ LocallyQuasiFinite f :=
  EtaleLocal.yoneda_map_iff

/-- A morphism to an algebraic space which is representable by schemes is locally quasi-finite
exactly when its base changes to schemes are locally of finite type and locally quasi-finite. -/
theorem iff_presheaf (hG : ∃ (V : Scheme.{u}) (b : yoneda.obj V ⟶ G), EtaleAtlas b) {f : F ⟶ G}
    (hf : yoneda.relativelyRepresentable f) :
    LocallyQuasiFiniteSpace f ↔
      MorphismProperty.presheaf (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite) f :=
  EtaleLocal.iff_presheaf hG hf

/-- **Composites** of locally quasi-finite morphisms of algebraic spaces are locally quasi-finite
(Stacks, Lemma 67.27.3 (03XK)). -/
@[stacks 03XK]
theorem comp {f : F ⟶ G} {g : G ⟶ H} (hf : LocallyQuasiFiniteSpace f)
    (hg : LocallyQuasiFiniteSpace g) : LocallyQuasiFiniteSpace (f ≫ g) :=
  EtaleLocal.comp hf hg

/-- Locally quasi-finite morphisms of algebraic spaces are stable under composition. -/
instance isStableUnderComposition : LocallyQuasiFiniteSpace.{u}.IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ hf.comp hg⟩

/-- Being locally quasi-finite is invariant under isomorphism. -/
instance respectsIso : LocallyQuasiFiniteSpace.{u}.RespectsIso :=
  EtaleLocal.respectsIso _

/-- **Base changes** of locally quasi-finite morphisms of algebraic spaces are locally quasi-finite
(Stacks, Lemma 67.27.4 (03XL)). -/
@[stacks 03XL]
theorem of_isPullback {E : SchemePresheaf.{u}} {fst : E ⟶ F} {snd : E ⟶ G} {f : F ⟶ H} {g : G ⟶ H}
    (sq : IsPullback fst snd f g)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c)
    (hf : LocallyQuasiFiniteSpace f) : LocallyQuasiFiniteSpace snd :=
  EtaleLocal.of_isPullback sq hG hf

/-- **Base change**, for the chosen fibre product: if `f : F ⟶ H` is locally quasi-finite, so is the
second projection `F ×_H G ⟶ G` for every `g : G ⟶ H` from an algebraic space. -/
theorem pullback_snd {f : F ⟶ H} (hf : LocallyQuasiFiniteSpace f)
    (hG : ∃ (W : Scheme.{u}) (c : yoneda.obj W ⟶ G), EtaleAtlas c) (g : G ⟶ H) :
    LocallyQuasiFiniteSpace (pullback.snd f g) :=
  hf.of_isPullback (.of_hasPullback f g) hG

/-- **Étale morphisms** of algebraic spaces are locally quasi-finite (Stacks, Lemma 67.39.5
(03XU)). -/
@[stacks 03XU]
theorem of_etale {f : F ⟶ G} (hf : IsEtaleSpace f) : LocallyQuasiFiniteSpace f :=
  EtaleLocal.mono (fun _ _ _ (_ : Etale _) ↦ ⟨inferInstance, inferInstance⟩) _
    (isEtaleSpace_def ▸ hf)

/-- **Monomorphisms locally of finite type** are locally quasi-finite. -/
theorem of_mono {f : F ⟶ G} [Mono f] (hf : LocallyOfFiniteTypeSpace f) :
    LocallyQuasiFiniteSpace f := by
  obtain ⟨U, V, a, b, h, ha, hb, w, hh⟩ :=
    EtaleLocal.iff_exists_square.1 (locallyOfFiniteTypeSpace_def ▸ hf)
  -- The base change `U ×_V U ⟶ U` of the chart `h` along itself is a monomorphism followed by an
  -- étale morphism. So it is locally quasi-finite, and this descends to `h`.
  obtain ⟨_, k, e, _, _, hk⟩ := ha.exists_mono_etale_comp_eq_snd w
  have : LocallyOfFiniteType h := hh
  have : LocallyOfFiniteType (k ≫ e) := hk ▸ inferInstance
  have : LocallyOfFiniteType k := locallyOfFiniteType_of_comp k e
  have : LocallyQuasiFinite (pullback.snd h h) := hk ▸ inferInstance
  exact EtaleLocal.iff_exists_square.2 ⟨U, V, a, b, h, ha, hb, w, hh,
    .of_isPullback_of_range_subset (.of_hasPullback h h) subset_rfl⟩

end LocallyQuasiFiniteSpace

/-- The diagonal of an algebraic space is locally quasi-finite. -/
theorem IsAlgebraicSpace.locallyQuasiFiniteSpace_diag (hF : IsAlgebraicSpace F) :
    LocallyQuasiFiniteSpace (diag F) :=
  EtaleLocal.of_presheaf (hF.prod hF).exists_etaleAtlas
    (relative_monotone (fun _ _ _ h ↦ h.1.1) _ hF.diagonal_locallyQuasiFinite)

namespace AlgSpace

/-- Locally quasi-finite morphisms of algebraic spaces are stable under base change. -/
instance locallyQuasiFiniteSpace_isStableUnderBaseChange :
    (LocallyQuasiFiniteSpace.inverseImage toPresheaf.{u}).IsStableUnderBaseChange :=
  etaleLocal_isStableUnderBaseChange _

/-- Locally quasi-finite morphisms of algebraic spaces are stable under composition and contain the
identities. -/
instance locallyQuasiFiniteSpace_isMultiplicative :
    (LocallyQuasiFiniteSpace.inverseImage toPresheaf.{u}).IsMultiplicative :=
  etaleLocal_isMultiplicative _

end AlgSpace

end TauCeti.AlgebraicGeometry.Spaces
