/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.Frobenius.Perfect
public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
public import TauCeti.AlgebraicGeometry.Sites.SmallAffineZariski
public import TauCeti.RingTheory.Perfect.Colimit

import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.AlgebraicGeometry.Geometrically.Descent
import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.ReducedSubscheme
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Perfection of schemes

Let `p` be a prime. The *perfection* of a scheme `X` over `𝔽_p` is the universal perfect scheme
over `X`: a perfect scheme `X^perf` with a morphism `X^perf ⟶ X` through which every morphism from
a perfect scheme to `X` factors uniquely. Over an affine open `Spec A` of `X` it is the spectrum
of the colimit perfection of `A`, and the map `X^perf ⟶ X` is a universal homeomorphism, so passing
to the perfection does not change the underlying topology, even after base change.

The file first treats a `p`-radical ring map `φ : A ⟶ B` (Mathlib's `IsPRadical`), of which the
map from `A` to its colimit perfection `A → A^{1/p} → A^{1/p²} → ⋯` is the main example:

* `Spec.map φ : Spec B ⟶ Spec A` is a universal homeomorphism;
* every morphism from a perfect scheme `Y` to `Spec A` factors uniquely through `Spec.map φ`. When
  `B` is perfect, the scheme `Spec B` is itself perfect, so `Spec.map φ` is a coreflection of
  `Spec A` into perfect schemes.

For a general scheme `X` over `𝔽_p`, the perfection is glued with Mathlib's relative gluing on the
small affine Zariski site from the spectra `Spec (ColimitPerfection Γ(X, U))` over the affine opens
`U` of `X`. The colimit perfection `TauCeti.ColimitPerfection` is used rather than Mathlib's
`PerfectClosure`, which needs `CharP Γ(X, U) p` and so excludes the zero ring of sections over the
empty open; the two agree for rings of characteristic `p`
(`TauCeti.ColimitPerfection.ringEquivPerfectClosure`). The gluing applies because the colimit
perfection commutes with localization; it follows the construction of Mathlib's relative
normalization `AlgebraicGeometry.Scheme.Hom.normalization`. The universal property then follows
from the affine case by gluing lifts over the preimages of the affine opens of `X`.

The universal property makes the perfection functorial: a morphism `f : X ⟶ Y` of schemes over
`𝔽_p` has a perfection `f^perf : X^perf ⟶ Y^perf`, the unique morphism lying over `f`. It factors as
a universal homeomorphism `X^perf ⟶ X ×_Y Y^perf` followed by the base change of `f` along
`Y^perf ⟶ Y`, so the perfection preserves every property of morphisms that is stable under base
change and composition and holds for universal homeomorphisms. When `f` is étale, the base change
`X ×_Y Y^perf` is already perfect and the perfection square of `f` is cartesian. Conversely, since
`f^perf ≫ (Y^perf ⟶ Y) = (X^perf ⟶ X) ≫ f`, the perfection reflects every such property that
moreover descends along universal homeomorphisms: quasi-compactness, quasi-separatedness,
separatedness, universal closedness, universal injectivity, surjectivity and being a universal
homeomorphism.

## Main definitions

* `AlgebraicGeometry.Scheme.perfection X p hX`: the perfection `X^perf` of a scheme `X` with
  `hX : (p : Γ(X, ⊤)) = 0`.
* `AlgebraicGeometry.Scheme.fromPerfection X p hX`: its structure morphism `X^perf ⟶ X`.
* `AlgebraicGeometry.Scheme.perfectionCover X p hX`: the open cover of `X^perf` by the spectra
  `Spec (ColimitPerfection Γ(X, U))` over the affine opens `U` of `X`.
* `AlgebraicGeometry.Scheme.homPerfectionEquiv`: for a perfect scheme `T`, the bijection
  `(T ⟶ X^perf) ≃ (T ⟶ X)`.
* `AlgebraicGeometry.Scheme.Hom.perfection f p hX hY`: the perfection `f^perf : X^perf ⟶ Y^perf` of
  a morphism `f : X ⟶ Y`.
* `AlgebraicGeometry.Scheme.Hom.perfectionToPullback f p hX hY`: the comparison morphism
  `X^perf ⟶ X ×_Y Y^perf`.
* `AlgebraicGeometry.Scheme.Hom.perfectionIsoPerfectionPullback f p hX hY`: the isomorphism
  `X^perf ≅ (X ×_Y Y^perf)^perf` lifting the comparison morphism.

## Main results

* `TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.SpecMap_of_isPRadical`: if `φ` is
  `p`-radical and `p = 0` in its target, then `Spec.map φ` is a universal homeomorphism.
* `TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.SpecMap_perfectClosureOf` and
  `TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism.SpecMap_colimitPerfectionOf`: the instances
  that `Spec (PerfectClosure A p) ⟶ Spec A` and `Spec (ColimitPerfection A p hA) ⟶ Spec A` are
  universal homeomorphisms.
* `AlgebraicGeometry.Scheme.IsPerfect.bijective_comp_SpecMap`: for a perfect scheme `Y` and a
  `p`-radical `φ : A ⟶ B` with `p = 0` in `A`, composition with `Spec.map φ` is a bijection
  `(Y ⟶ Spec B) → (Y ⟶ Spec A)`.
* `AlgebraicGeometry.Scheme.IsPerfect.homSpecEquiv`: the corresponding equivalence of hom-sets.
* `AlgebraicGeometry.Scheme.isPullback_perfectionCover`: over an affine open `U` of `X`, the
  perfection of `X` is `Spec (ColimitPerfection Γ(X, U))`.
* `AlgebraicGeometry.Scheme.isUniversalHomeomorphism_fromPerfection`: `X^perf ⟶ X` is a universal
  homeomorphism.
* `AlgebraicGeometry.Scheme.isPerfect_perfection`: the perfection is a perfect scheme.
* `AlgebraicGeometry.Scheme.bijective_comp_fromPerfection`: the universal property, that
  composition with `X^perf ⟶ X` is a bijection `(T ⟶ X^perf) → (T ⟶ X)` for every perfect `T`.
* `AlgebraicGeometry.Scheme.isIso_fromPerfection`: a perfect scheme is its own perfection.
* `AlgebraicGeometry.Scheme.Hom.perfection_comp`: the perfection is functorial.
* `AlgebraicGeometry.Scheme.isPullback_perfection`: the perfection preserves cartesian squares.
* `AlgebraicGeometry.Scheme.Hom.isUniversalHomeomorphism_perfectionToPullback`: the comparison
  morphism `X^perf ⟶ X ×_Y Y^perf` is a universal homeomorphism.
* `AlgebraicGeometry.Scheme.Hom.perfection_mem_of_isUniversalHomeomorphism_le`: the perfection
  preserves every property of morphisms that is stable under base change and composition and holds
  for universal homeomorphisms. In particular the perfection of a quasi-compact, quasi-separated,
  affine, separated, integral or universally closed morphism, or of a universal homeomorphism, has
  the same property (Bhatt–Scholze 2017, Lemma 3.4 (i)–(vii), one direction).
* `AlgebraicGeometry.Scheme.Hom.perfection_mem_iff`: such a property that also descends along
  a class of morphisms containing the universal homeomorphisms holds for `f` exactly when it holds
  for `f^perf`.
* `AlgebraicGeometry.Scheme.Hom.quasiCompact_perfection_iff`,
  `AlgebraicGeometry.Scheme.Hom.quasiSeparated_perfection_iff`,
  `AlgebraicGeometry.Scheme.Hom.isSeparated_perfection_iff`,
  `AlgebraicGeometry.Scheme.Hom.universallyClosed_perfection_iff` and
  `AlgebraicGeometry.Scheme.Hom.isUniversalHomeomorphism_perfection_iff`: `f` is quasi-compact,
  quasi-separated, separated, universally closed or a universal homeomorphism exactly when `f^perf`
  is (Bhatt–Scholze 2017, Lemma 3.4 (i), (ii), (iv), (vi), (vii)); likewise for surjectivity and
  universal injectivity.
* `AlgebraicGeometry.Scheme.Hom.geometricallyConnected_perfection_iff`: `f^perf` is geometrically
  connected exactly when `f` is.
* `AlgebraicGeometry.Scheme.Hom.isIso_perfectionToPullback_iff`: the comparison morphism is an
  isomorphism exactly when `X ×_Y Y^perf` is perfect.
* `AlgebraicGeometry.Scheme.Hom.isPullback_perfection_iff`: the perfection square of `f` is
  cartesian exactly when `X ×_Y Y^perf` is perfect.
* `AlgebraicGeometry.Scheme.Hom.isPullback_perfection_of_etale`: the perfection square of an étale
  morphism is cartesian; hence the perfection of an étale morphism or of an open immersion is again
  étale or an open immersion (Bhatt–Scholze 2017, Lemma 3.4 (ix), (xi)).
* `AlgebraicGeometry.Scheme.Hom.perfectionCover_f_perfection`: on the charts of the perfections over
  affine opens `V` of `X` and `U` of `Y` with `V ≤ f ⁻¹ᵁ U`, the perfection of `f` is the spectrum
  of the map of colimit perfections induced by `Γ(Y, U) ⟶ Γ(X, V)`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_perfection_app`: over an affine open with affine
  preimage, the perfection of a morphism is the spectrum of the induced map on colimit perfections.
  By `TauCeti.ColimitPerfection.map_surjective` and Mathlib's criterion for closed immersions,
  `AlgebraicGeometry.Scheme.Hom.isClosedImmersion_perfection` makes the perfection of a closed
  immersion a closed immersion (Bhatt–Scholze 2017, Lemma 3.4 (viii)).
* `AlgebraicGeometry.Scheme.Hom.isImmersion_perfection`: the perfection of an immersion is an
  immersion (Bhatt–Scholze 2017, Lemma 3.4 (x)).
* `AlgebraicGeometry.Scheme.Hom.exists_isClosedImmersion_comp_perfection_eq`: every reduced closed
  subscheme of `X^perf` is the perfection of a closed subscheme of `X`.

## References

* B. Bhatt and P. Scholze, *Projectivity of the Witt vector affine Grassmannian*, Invent. Math.
  209 (2017), Definition 3.1, Lemma 3.4 and Proposition 3.13.
* The Stacks Project, [Tag 04DF](https://stacks.math.columbia.edu/tag/04DF), the integral
  characterization of universal homeomorphisms.
* The Stacks Project, [Tag 01LL](https://stacks.math.columbia.edu/tag/01LL), gluing relative
  spectra over the affine opens of a scheme.
-/

public section

open CategoryTheory Opposite Polynomial

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {A B : CommRingCat.{u}} (φ : A ⟶ B) (p : ℕ) [Fact p.Prime]

/-- **The spectrum of a `p`-radical ring map is a universal homeomorphism.** If `φ : A ⟶ B` is
`p`-radical and `p = 0` in `B`, then `Spec.map φ : Spec B ⟶ Spec A` is integral, universally
injective and surjective. -/
theorem IsUniversalHomeomorphism.SpecMap_of_isPRadical [IsPRadical φ.hom p] (hB : (p : B) = 0) :
    IsUniversalHomeomorphism (Spec.map φ) := by
  refine (IsUniversalHomeomorphism.SpecMap_iff φ).2
    ⟨IsPRadical.isIntegral φ.hom p, fun K _ g₁ g₂ hg ↦ ?_,
      (IsPRadical.isHomeomorph_comap φ.hom p).surjective⟩
  -- A field receiving a map from `B` has characteristic `p`, and is reduced, so two maps into it
  -- agreeing on `A` agree.
  have : CharP K p :=
    (CharP.charP_iff_prime_eq_zero Fact.out).2 (by rw [← map_natCast g₁, hB, map_zero])
  exact IsPRadical.injective_comp K φ.hom p hg

/-- **The perfection of an affine scheme is a universal homeomorphism**: for a ring `A` of
characteristic `p`, the map `Spec (PerfectClosure A p) ⟶ Spec A` is a universal homeomorphism. -/
instance IsUniversalHomeomorphism.SpecMap_perfectClosureOf (A : Type u) [CommRing A] [CharP A p] :
    IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (PerfectClosure.of A p))) :=
  have : IsPRadical (CommRingCat.ofHom (PerfectClosure.of A p)).hom p :=
    PerfectClosure.isPRadical A p
  SpecMap_of_isPRadical _ p (CharP.cast_eq_zero _ p)

/-- The spectrum of the map from a ring in which `p` vanishes to its colimit perfection is a
universal homeomorphism. -/
instance IsUniversalHomeomorphism.SpecMap_colimitPerfectionOf (A : Type u) [CommRing A]
    (hA : (p : A) = 0) :
    IsUniversalHomeomorphism (Spec.map (CommRingCat.ofHom (ColimitPerfection.of A p hA))) :=
  have : IsPRadical (CommRingCat.ofHom (ColimitPerfection.of A p hA)).hom p :=
    ColimitPerfection.isPRadical A p hA
  SpecMap_of_isPRadical _ p ColimitPerfection.natCast_eq_zero

end TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IsPerfect

variable {A B : CommRingCat.{u}} (φ : A ⟶ B) {p : ℕ} [Fact p.Prime] (Y : Scheme.{u})
  [IsPerfect Y p]

/-- **Morphisms from a perfect scheme lift uniquely along the spectrum of a `p`-radical map.** If
`Y` is perfect and `φ : A ⟶ B` is `p`-radical with `p = 0` in `A`, then composition with
`Spec.map φ` is a bijection from morphisms `Y ⟶ Spec B` to morphisms `Y ⟶ Spec A`. -/
theorem bijective_comp_SpecMap [IsPRadical φ.hom p] (hA : (p : A) = 0) :
    Function.Bijective fun f : Y ⟶ Spec B ↦ f ≫ Spec.map φ := by
  -- Under the Γ–Spec adjunction, a morphism `Y ⟶ Spec R` is a ring map `R ⟶ Γ(Y, ⊤)`, and composing
  -- with `Spec.map φ` corresponds to precomposing that ring map with `φ`.
  let e (R : CommRingCat.{u}) : (R ⟶ Γ(Y, ⊤)) ≃ (Y ⟶ Spec R) :=
    (opEquiv _ _).symm.trans (ΓSpec.adjunction.homEquiv Y (op R))
  have he (g : B ⟶ Γ(Y, ⊤)) : e B g ≫ Spec.map φ = e A (φ ≫ g) :=
    (ΓSpec.adjunction.homEquiv_naturality_right _ φ.op).symm
  have h : Function.Bijective fun g : B ⟶ Γ(Y, ⊤) ↦ φ ≫ g :=
    (ConcreteCategory.homEquiv (X := A) (Y := Γ(Y, ⊤))).symm.bijective.comp <|
      (IsPRadical.bijective_comp φ.hom p hA).comp
        (ConcreteCategory.homEquiv (X := B) (Y := Γ(Y, ⊤))).bijective
  convert (e A).bijective.comp (h.comp (e B).symm.bijective) using 1
  ext1 f
  simp [← he]

/-- For a perfect scheme `Y` and a `p`-radical `φ : A ⟶ B` with `p = 0` in `A`, the bijection
`(Y ⟶ Spec B) ≃ (Y ⟶ Spec A)` given by composition with `Spec.map φ`. Its inverse lifts a morphism
`Y ⟶ Spec A` to `Spec B`. -/
noncomputable def homSpecEquiv [IsPRadical φ.hom p] (hA : (p : A) = 0) :
    (Y ⟶ Spec B) ≃ (Y ⟶ Spec A) :=
  .ofBijective _ (bijective_comp_SpecMap φ Y hA)

@[simp]
theorem homSpecEquiv_apply [IsPRadical φ.hom p] (hA : (p : A) = 0) (f : Y ⟶ Spec B) :
    homSpecEquiv φ Y hA f = f ≫ Spec.map φ :=
  (rfl)

/-- The lift of a morphism `g : Y ⟶ Spec A` along `Spec.map φ` composes with `Spec.map φ` to
`g`. -/
@[reassoc (attr := simp)]
theorem homSpecEquiv_symm_comp [IsPRadical φ.hom p] (hA : (p : A) = 0) (g : Y ⟶ Spec A) :
    (homSpecEquiv φ Y hA).symm g ≫ Spec.map φ = g :=
  (homSpecEquiv φ Y hA).apply_symm_apply g

end AlgebraicGeometry.Scheme.IsPerfect

/-! ### The perfection of a scheme -/

namespace AlgebraicGeometry.Scheme

open TauCeti TauCeti.AlgebraicGeometry AffineZariskiSite

noncomputable section

section ColimitPerfection

variable {A : Type u} [CommRing A] {p : ℕ} [Fact p.Prime]

/-- The spectrum of the colimit perfection of a ring in which `p` vanishes is perfect. -/
instance isPerfect_Spec_colimitPerfection (hA : (p : A) = 0) :
    IsPerfect (Spec (.of (ColimitPerfection A p hA))) p :=
  (isPerfect_Spec_iff _).2 ⟨ColimitPerfection.natCast_eq_zero, inferInstance⟩

end ColimitPerfection

section Construction

variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (hX : (p : Γ(X, ⊤)) = 0)

/-- The presheaf of colimit perfections of the rings of sections of a scheme `X` over `𝔽_p`,
`U ↦ ColimitPerfection Γ(X, U)`. -/
@[expose]
def perfectionPresheaf : X.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj U := .of (ColimitPerfection Γ(X, U.unop) p (natCast_app_eq_zero hX U.unop))
  map i := CommRingCat.ofHom (ColimitPerfection.map _ _ (X.presheaf.map i).hom)
  map_id U := by
    ext1
    simp
  map_comp i j := by
    ext1
    simp [← ColimitPerfection.map_comp]

@[simp]
theorem perfectionPresheaf_obj (U : X.Opensᵒᵖ) :
    (X.perfectionPresheaf p hX).obj U =
      .of (ColimitPerfection Γ(X, U.unop) p (natCast_app_eq_zero hX U.unop)) :=
  (rfl)

@[simp]
theorem perfectionPresheaf_map {U V : X.Opensᵒᵖ} (i : U ⟶ V) :
    (X.perfectionPresheaf p hX).map i =
      CommRingCat.ofHom (ColimitPerfection.map _ _ (X.presheaf.map i).hom) :=
  (rfl)

/-- The structure morphism from the structure presheaf of `X` to its presheaf of colimit
perfections. -/
def toPerfectionPresheaf : X.presheaf ⟶ X.perfectionPresheaf p hX where
  app U := CommRingCat.ofHom (ColimitPerfection.of _ p _)
  naturality _ _ i := by
    ext1
    exact (ColimitPerfection.map_comp_of _ (X.presheaf.map i).hom).symm

@[simp]
theorem toPerfectionPresheaf_app (U : X.Opensᵒᵖ) :
    (X.toPerfectionPresheaf p hX).app U =
      CommRingCat.ofHom (ColimitPerfection.of _ p (natCast_app_eq_zero hX U.unop)) :=
  (rfl)

/-- On the affine opens of `X`, the presheaf of colimit perfections is coequifibered over the
structure presheaf: over a basic open `D(f)` of an affine open `U`, it is the localization away
from `f` of the colimit perfection of `Γ(X, U)`. -/
theorem coequifibered_toPerfectionPresheaf :
    ((toOpensFunctor X).op.whiskerLeft (X.toPerfectionPresheaf p hX)).Coequifibered :=
  coequifibered_iff_forall_isLocalizationAway.mpr fun U f ↦
    have := U.property.isLocalization_basicOpen f
    ColimitPerfection.isLocalization_away (A' := Γ(X, X.basicOpen f))
      (hA := natCast_app_eq_zero hX U.val) f (natCast_app_eq_zero hX _)

/-- The relative gluing datum of the perfection of `X`: the affine schemes
`Spec (ColimitPerfection Γ(X, U))` over the affine opens `U` of `X`. -/
@[expose]
def perfectionGluingData : (directedCover X).RelativeGluingData :=
  relativeGluingData (X.coequifibered_toPerfectionPresheaf p hX)

/-- The *perfection* `X^perf` of a scheme `X` over `𝔽_p`, glued from the spectra of the colimit
perfections `Spec (ColimitPerfection Γ(X, U))` over the affine opens `U` of `X`. It is perfect
(`AlgebraicGeometry.Scheme.isPerfect_perfection`) and universal among perfect schemes over `X`
(`AlgebraicGeometry.Scheme.bijective_comp_fromPerfection`). -/
@[expose]
def perfection : Scheme.{u} :=
  (X.perfectionGluingData p hX).glued

/-- The structure morphism `X^perf ⟶ X` of the perfection. -/
def fromPerfection : X.perfection p hX ⟶ X :=
  (X.perfectionGluingData p hX).toBase

/-- The open cover of the perfection of `X` by the spectra of the colimit perfections of the rings
of sections of `X` over its affine opens. -/
@[expose]
def perfectionCover : (X.perfection p hX).OpenCover :=
  (X.perfectionGluingData p hX).cover

instance isOpenImmersion_perfectionCover_f (U : X.AffineZariskiSite) :
    IsOpenImmersion ((X.perfectionCover p hX).f U) :=
  isOpenImmersion_relativeGluingData_cover_f (X.coequifibered_toPerfectionPresheaf p hX) U

theorem perfectionCover_X (U : X.AffineZariskiSite) :
    (X.perfectionCover p hX).X U =
      Spec (.of (ColimitPerfection Γ(X, U.val) p (natCast_app_eq_zero hX U.val))) :=
  (rfl)

/-- Over an affine open `U` of `X`, the structure morphism of the perfection is `Spec` of the map
from `Γ(X, U)` to its colimit perfection. -/
@[reassoc (attr := simp)]
theorem perfectionCover_f_fromPerfection (U : X.AffineZariskiSite) :
    (X.perfectionCover p hX).f U ≫ X.fromPerfection p hX =
      Spec.map ((X.toPerfectionPresheaf p hX).app (op U.val)) ≫ U.property.fromSpec :=
  relativeGluingData_cover_f_toBase (X.coequifibered_toPerfectionPresheaf p hX) U

/-- The map from the ring of sections of `X` over an open to its colimit perfection is
`p`-radical. -/
instance isPRadical_toPerfectionPresheaf_app (U : X.Opensᵒᵖ) :
    IsPRadical ((X.toPerfectionPresheaf p hX).app U).hom p :=
  ColimitPerfection.isPRadical _ p _

/-- The preimage of an affine open `U` of `X` in the perfection is the chart over `U`. -/
theorem fromPerfection_preimage (U : X.AffineZariskiSite) :
    X.fromPerfection p hX ⁻¹ᵁ U.val = ((X.perfectionCover p hX).f U).opensRange :=
  relativeGluingData_toBase_preimage (X.coequifibered_toPerfectionPresheaf p hX) U

/-- **The perfection is affine-locally the colimit perfection**: over an affine open `U` of `X`,
the perfection of `X` is `Spec (ColimitPerfection Γ(X, U))`. -/
theorem isPullback_perfectionCover (U : X.AffineZariskiSite) :
    IsPullback (Spec.map ((X.toPerfectionPresheaf p hX).app (op U.val)) ≫ U.property.isoSpec.inv)
      ((X.perfectionCover p hX).f U) U.val.ι (X.fromPerfection p hX) :=
  isPullback_relativeGluingData_cover (X.coequifibered_toPerfectionPresheaf p hX) U

/-- The structure morphism of the perfection is affine. -/
instance isAffineHom_fromPerfection : IsAffineHom (X.fromPerfection p hX) :=
  isAffineHom_relativeGluingData_toBase (X.coequifibered_toPerfectionPresheaf p hX)

/-- A morphism property which is local on the target holds for the structure morphism of the
perfection of `X` exactly when it holds for `Spec` of the maps from the rings of sections of `X`
over its affine opens to their colimit perfections. -/
theorem fromPerfection_iff (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] :
    P (X.fromPerfection p hX) ↔ ∀ U : X.affineOpens,
      P (Spec.map (CommRingCat.ofHom (ColimitPerfection.of _ p (natCast_app_eq_zero hX U.val))))
          := by
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := P) _ (iSup_affineOpens_eq_top X)]
  refine forall_congr' fun U ↦ ?_
  -- Over `U`, the restriction of the structure morphism is the chart of the perfection over `U`.
  have h := X.isPullback_perfectionCover p hX ⟨U.val, U.property⟩
  have h' := isPullback_morphismRestrict (X.fromPerfection p hX) U.val
  rw [← P.cancel_left_of_respectsIso (h.isoIsPullback _ _ h').hom,
    h.isoIsPullback_hom_fst _ _ h', P.cancel_right_of_respectsIso, toPerfectionPresheaf_app]
  -- The two sides differ only in the affine open: the repackaged `⟨U.1, U.2⟩ : X.AffineZariskiSite`
  -- has underlying open `U.1`, by definition.
  rfl

/-- **The perfection of a scheme is a universal homeomorphism onto it.** -/
instance isUniversalHomeomorphism_fromPerfection :
    IsUniversalHomeomorphism (X.fromPerfection p hX) :=
  (X.fromPerfection_iff p hX _).2 fun _ ↦ inferInstance

/-- The prime `p` vanishes on the perfection of `X`. -/
theorem natCast_perfection_eq_zero : (p : Γ(X.perfection p hX, ⊤)) = 0 :=
  natCast_eq_zero_of_hom (X.fromPerfection p hX) hX

/-- **The perfection of a scheme is perfect**: it is covered by the spectra of colimit
perfections, which are perfect. -/
instance isPerfect_perfection : IsPerfect (X.perfection p hX) p :=
  IsPerfect.of_openCover (X.perfectionCover p hX)
    (fun U ↦ isPerfect_Spec_colimitPerfection (natCast_app_eq_zero hX U.val))

/-- **A perfect scheme is its own perfection**: the structure morphism of the perfection of a
perfect scheme is an isomorphism. -/
instance isIso_fromPerfection [IsPerfect X p] : IsIso (X.fromPerfection p hX) := by
  refine (MorphismProperty.isomorphisms.iff _).1
    ((X.fromPerfection_iff p hX (MorphismProperty.isomorphisms Scheme)).2 fun U ↦ ?_)
  have : IsIso (CommRingCat.ofHom (ColimitPerfection.of Γ(X, U.val) p
      (natCast_app_eq_zero hX U.val))) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (ColimitPerfection.of_bijective _ p _)
  exact (MorphismProperty.isomorphisms.iff _).2 inferInstance

/-! ### The universal property of the perfection -/

section UniversalProperty

variable {X p hX} {T : Scheme.{u}} [IsPerfect T p]

omit [IsPerfect T p] in
/-- A morphism to the perfection of `X` maps the preimage of an affine open `U` of `X` into the
chart of the perfection over `U`. -/
private theorem range_comp_subset_range_perfectionCover_f (c : T ⟶ X.perfection p hX)
    (U : X.AffineZariskiSite) {W : T.Opens} (hW : W ≤ (c ≫ X.fromPerfection p hX) ⁻¹ᵁ U.val) :
    Set.range (W.ι ≫ c) ⊆ Set.range ((X.perfectionCover p hX).f U) := by
  rintro _ ⟨x, rfl⟩
  have hx : c (W.ι x) ∈ X.fromPerfection p hX ⁻¹ᵁ U.val := hW x.property
  rw [fromPerfection_preimage] at hx
  exact hx

/-- **Morphisms from a perfect scheme to the perfection are determined over `X`**: two morphisms
`T ⟶ X^perf` from a perfect scheme `T` agree once they agree after composing to `X`. -/
theorem perfection_hom_ext {a b : T ⟶ X.perfection p hX}
    (h : a ≫ X.fromPerfection p hX = b ≫ X.fromPerfection p hX) : a = b := by
  refine (T.openCoverOfIsOpenCover _
    ((Scheme.AffineZariskiSite.isOpenCover_toOpens X).comap
      (a ≫ X.fromPerfection p hX).base.hom')).hom_ext _ _
    fun (U : X.AffineZariskiSite) ↦ ?_
  -- Over the preimage `W` of the affine open `U`, both morphisms land in the chart over `U`, which
  -- is the spectrum of a `p`-radical extension of `Γ(X, U)`.
  let W := (a ≫ X.fromPerfection p hX) ⁻¹ᵁ U.val
  let ι := (X.perfectionCover p hX).f U
  have : IsOpenImmersion ι := X.isOpenImmersion_perfectionCover_f p hX U
  let φ := (X.toPerfectionPresheaf p hX).app (op U.val)
  -- After composing to `X`, a lift `l` of `W.ι ≫ c` to the chart is `W.ι ≫ c ≫ fromPerfection`.
  have key (c : T ⟶ X.perfection p hX) (l : (W : Scheme) ⟶ (X.perfectionCover p hX).X U)
      (hl : l ≫ ι = W.ι ≫ c) :
      (l ≫ Spec.map φ) ≫ U.property.fromSpec = W.ι ≫ c ≫ X.fromPerfection p hX := by
    have h₁ := X.perfectionCover_f_fromPerfection p hX U
    calc (l ≫ Spec.map φ) ≫ U.property.fromSpec = l ≫ ι ≫ X.fromPerfection p hX := by
          simp only [ι, h₁, φ]
          exact Category.assoc _ _ _
      _ = W.ι ≫ c ≫ X.fromPerfection p hX := by simp only [reassoc_of% hl]
  have ha := IsOpenImmersion.lift_fac ι (W.ι ≫ a)
    (range_comp_subset_range_perfectionCover_f a U le_rfl)
  have hb := IsOpenImmersion.lift_fac ι (W.ι ≫ b)
    (range_comp_subset_range_perfectionCover_f b U (h ▸ le_rfl))
  have hl := (IsPerfect.bijective_comp_SpecMap φ W (natCast_app_eq_zero hX U.val)).1
    ((cancel_mono U.property.fromSpec).1 ((key a _ ha).trans
      ((congrArg (W.ι ≫ ·) h).trans (key b _ hb).symm)))
  exact ha.symm.trans ((congrArg (· ≫ ι) hl).trans hb)

/-- The lift of a morphism `T ⟶ X` from a perfect scheme `T` to the chart of the perfection of
`X` over an affine open `U`, defined on the preimage of `U`. -/
private def liftPerfectionCover (g : T ⟶ X) (U : X.AffineZariskiSite) :
    (g ⁻¹ᵁ U.val : Scheme) ⟶ X.perfection p hX :=
  (IsPerfect.homSpecEquiv ((X.toPerfectionPresheaf p hX).app (op U.val)) (g ⁻¹ᵁ U.val)
      (natCast_app_eq_zero hX U.val)).symm ((g ∣_ U.val) ≫ U.property.isoSpec.hom) ≫
    (X.perfectionCover p hX).f U

private theorem liftPerfectionCover_fromPerfection (g : T ⟶ X) (U : X.AffineZariskiSite) :
    liftPerfectionCover (hX := hX) g U ≫ X.fromPerfection p hX = (g ⁻¹ᵁ U.val).ι ≫ g := by
  -- The rewrites are spelled out as a chain of equalities: the small affine Zariski site is not
  -- reducibly a subtype, so `rw` cannot abstract its elements.
  rw [liftPerfectionCover]
  refine (Category.assoc _ _ _).trans ?_
  refine (_ ≫= X.perfectionCover_f_fromPerfection p hX U).trans ?_
  refine (IsPerfect.homSpecEquiv_symm_comp_assoc _ _ _ _ _).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  exact (_ ≫= U.property.isoSpec_hom_fromSpec).trans (morphismRestrict_ι g U.val)

/-- **The universal property of the perfection.** For a perfect scheme `T`, composition with the
structure morphism `X^perf ⟶ X` is a bijection from morphisms `T ⟶ X^perf` to morphisms
`T ⟶ X`. Thus the perfection is a coreflection of `X` into perfect schemes. -/
theorem bijective_comp_fromPerfection :
    Function.Bijective fun g : T ⟶ X.perfection p hX ↦ g ≫ X.fromPerfection p hX := by
  refine ⟨fun a b h ↦ perfection_hom_ext h, fun g ↦ ?_⟩
  let 𝒱 := T.openCoverOfIsOpenCover _
    ((Scheme.AffineZariskiSite.isOpenCover_toOpens X).comap g.base.hom')
  -- Glue the lifts over the preimages of the affine opens of `X`; they agree on overlaps by
  -- uniqueness of lifts from perfect schemes.
  have (U : X.AffineZariskiSite) : IsPerfect (𝒱.X U) p := IsPerfect.opens _
  refine ⟨𝒱.glueMorphisms (fun (U : X.AffineZariskiSite) ↦ liftPerfectionCover g U)
    fun (U V : X.AffineZariskiSite) ↦ perfection_hom_ext ?_, ?_⟩
  · refine (Category.assoc _ _ _).trans ((_ ≫= liftPerfectionCover_fromPerfection g U).trans ?_)
    exact (Limits.pullback.condition_assoc g).trans
      ((_ ≫= liftPerfectionCover_fromPerfection g V).symm.trans (Category.assoc _ _ _).symm)
  · refine 𝒱.hom_ext _ _ fun (U : X.AffineZariskiSite) ↦ ?_
    exact (Cover.ι_glueMorphisms_assoc _ _ _ _ _).trans (liftPerfectionCover_fromPerfection g U)

variable (X p hX T)

/-- For a perfect scheme `T`, the bijection `(T ⟶ X^perf) ≃ (T ⟶ X)` given by composition with the
structure morphism of the perfection. Its inverse lifts a morphism `T ⟶ X` to the perfection. -/
def homPerfectionEquiv : (T ⟶ X.perfection p hX) ≃ (T ⟶ X) :=
  .ofBijective _ bijective_comp_fromPerfection

variable {X p hX T}

@[simp]
theorem homPerfectionEquiv_apply (g : T ⟶ X.perfection p hX) :
    X.homPerfectionEquiv p hX T g = g ≫ X.fromPerfection p hX :=
  (rfl)

/-- The lift of a morphism `g : T ⟶ X` to the perfection composes with `X^perf ⟶ X` to `g`. -/
@[reassoc (attr := simp)]
theorem homPerfectionEquiv_symm_comp (g : T ⟶ X) :
    (X.homPerfectionEquiv p hX T).symm g ≫ X.fromPerfection p hX = g :=
  (X.homPerfectionEquiv p hX T).apply_symm_apply g

/-- The lift to the perfection is natural in the perfect source: lifting `h ≫ g` for a morphism
`h : T' ⟶ T` of perfect schemes is `h` followed by the lift of `g`. -/
@[simp, reassoc]
theorem homPerfectionEquiv_symm_comp_left {T' : Scheme.{u}} [IsPerfect T' p] (h : T' ⟶ T)
    (g : T ⟶ X) :
    (X.homPerfectionEquiv p hX T').symm (h ≫ g) = h ≫ (X.homPerfectionEquiv p hX T).symm g :=
  perfection_hom_ext (by simp)

end UniversalProperty

end Construction

/-! ### Functoriality of the perfection -/

section Functoriality

open Limits

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (p : ℕ) [Fact p.Prime]
  (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0)

namespace Hom

/-- The *perfection* `f^perf : X^perf ⟶ Y^perf` of a morphism `f : X ⟶ Y` of schemes over `𝔽_p`:
the unique morphism lying over `f`, that is with `f^perf ≫ (Y^perf ⟶ Y) = (X^perf ⟶ X) ≫ f`. -/
def perfection : X.perfection p hX ⟶ Y.perfection p hY :=
  (Y.homPerfectionEquiv p hY _).symm (X.fromPerfection p hX ≫ f)

/-- The perfection of `f` lies over `f`. -/
@[reassoc (attr := simp)]
theorem perfection_fromPerfection :
    f.perfection p hX hY ≫ Y.fromPerfection p hY = X.fromPerfection p hX ≫ f :=
  homPerfectionEquiv_symm_comp _

/-- The perfection of `f` is the only morphism `X^perf ⟶ Y^perf` lying over `f`. -/
@[simp]
theorem eq_perfection_iff (φ : X.perfection p hX ⟶ Y.perfection p hY) :
    φ = f.perfection p hX hY ↔ φ ≫ Y.fromPerfection p hY = X.fromPerfection p hX ≫ f :=
  ⟨fun h ↦ h ▸ f.perfection_fromPerfection p hX hY,
    fun h ↦ perfection_hom_ext (h.trans (f.perfection_fromPerfection p hX hY).symm)⟩

@[simp]
theorem perfection_id : Hom.perfection (𝟙 X) p hX hX = 𝟙 _ :=
  perfection_hom_ext (by simp)

/-- The perfection is functorial. The intermediate hypothesis that `p` vanishes on `Y` is the one
induced by `g`, so that `simp` can apply this lemma; any other proof of it is equal to this one. -/
@[reassoc, simp]
theorem perfection_comp :
    (f ≫ g).perfection p hX hZ = f.perfection p hX (natCast_eq_zero_of_hom g hZ) ≫
      g.perfection p (natCast_eq_zero_of_hom g hZ) hZ :=
  perfection_hom_ext (by simp)

/-- The perfection of an isomorphism is an isomorphism. -/
instance [IsIso f] : IsIso (f.perfection p hX hY) :=
  ⟨(inv f).perfection p hY hX, by simp [← perfection_comp], by simp [← perfection_comp]⟩

end Hom

/-- The lift to the perfection is natural in the target: lifting `g ≫ f` to the perfection of `Y`
is the lift of `g` to the perfection of `X` followed by the perfection of `f`. -/
@[reassoc (attr := simp)]
theorem homPerfectionEquiv_symm_comp_perfection {T : Scheme.{u}} [IsPerfect T p] (g : T ⟶ X) :
    (X.homPerfectionEquiv p hX T).symm g ≫ f.perfection p hX hY =
      (Y.homPerfectionEquiv p hY T).symm (g ≫ f) :=
  perfection_hom_ext (by simp)

/-- The perfection of the structure morphism `X^perf ⟶ X` is an isomorphism
`(X^perf)^perf ≅ X^perf`: it is the structure morphism of the perfection of the perfect scheme
`X^perf`. -/
instance isIso_perfection_fromPerfection (hX' : (p : Γ(X.perfection p hX, ⊤)) = 0) :
    IsIso ((X.fromPerfection p hX).perfection p hX' hX) := by
  rw [← ((X.fromPerfection p hX).eq_perfection_iff p hX' hX
    ((X.perfection p hX).fromPerfection p hX')).2 rfl]
  infer_instance

/-- **The perfection preserves pullbacks.** The perfection of a cartesian square of schemes over
`𝔽_p` is cartesian, since the perfection is a coreflection into perfect schemes and a fibre product
of perfect schemes is perfect. -/
theorem isPullback_perfection {W S : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y} {f₁ : X ⟶ S}
    {g₁ : Y ⟶ S} (h : IsPullback fst snd f₁ g₁) (hW : (p : Γ(W, ⊤)) = 0)
    (hS : (p : Γ(S, ⊤)) = 0) :
    IsPullback (fst.perfection p hW hX) (snd.perfection p hW hY) (f₁.perfection p hX hS)
      (g₁.perfection p hY hS) := by
  have w : fst.perfection p hW hX ≫ f₁.perfection p hX hS =
      snd.perfection p hW hY ≫ g₁.perfection p hY hS :=
    perfection_hom_ext (by simp [h.w])
  -- The inverse comparison morphism lifts the map from the fibre product of the perfections, which
  -- is perfect, to `W`.
  have w' : (pullback.fst (f₁.perfection p hX hS) (g₁.perfection p hY hS) ≫
      X.fromPerfection p hX) ≫ f₁ =
      (pullback.snd (f₁.perfection p hX hS) (g₁.perfection p hY hS) ≫
        Y.fromPerfection p hY) ≫ g₁ := by
    rw [Category.assoc, Category.assoc, ← Hom.perfection_fromPerfection f₁ p hX hS,
      ← Hom.perfection_fromPerfection g₁ p hY hS, pullback.condition_assoc]
  refine .of_iso_pullback ⟨w⟩
    { hom := pullback.lift _ _ w
      inv := (W.homPerfectionEquiv p hW _).symm (h.lift _ _ w')
      hom_inv_id := perfection_hom_ext (h.hom_ext (by simp [h.lift_fst]) (by simp [h.lift_snd]))
      inv_hom_id := pullback.hom_ext (perfection_hom_ext (by simp [h.lift_fst]))
        (perfection_hom_ext (by simp [h.lift_snd])) }
    (by simp) (by simp)

namespace Hom

/-- The comparison morphism `X^perf ⟶ X ×_Y Y^perf` from the perfection of `X` to the base change
of `f` along the perfection of `Y`, with components `X^perf ⟶ X` and `f^perf`. -/
def perfectionToPullback : X.perfection p hX ⟶ pullback f (Y.fromPerfection p hY) :=
  pullback.lift (X.fromPerfection p hX) (f.perfection p hX hY)
    (f.perfection_fromPerfection p hX hY).symm

@[reassoc (attr := simp)]
theorem perfectionToPullback_fst :
    f.perfectionToPullback p hX hY ≫ pullback.fst _ _ = X.fromPerfection p hX :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem perfectionToPullback_snd :
    f.perfectionToPullback p hX hY ≫ pullback.snd _ _ = f.perfection p hX hY :=
  pullback.lift_snd _ _ _

/-- **The perfection of `X` is also the perfection of the base change `X ×_Y Y^perf`.** The
comparison morphism `X^perf ⟶ X ×_Y Y^perf` lifts to an isomorphism `X^perf ≅ (X ×_Y Y^perf)^perf`,
whose inverse is the perfection of the projection `X ×_Y Y^perf ⟶ X`. -/
def perfectionIsoPerfectionPullback :
    X.perfection p hX ≅ (pullback f (Y.fromPerfection p hY)).perfection p
      (natCast_eq_zero_of_hom (pullback.fst _ _) hX) where
  hom := ((pullback f (Y.fromPerfection p hY)).homPerfectionEquiv p
      (natCast_eq_zero_of_hom (pullback.fst _ _) hX) _).symm (f.perfectionToPullback p hX hY)
  inv := (pullback.fst f (Y.fromPerfection p hY)).perfection p _ hX
  hom_inv_id := perfection_hom_ext (by simp)
  inv_hom_id := by
    refine perfection_hom_ext ?_
    -- After composing to `X ×_Y Y^perf`, compare the two components; the second lands in the
    -- perfection `Y^perf`, so it suffices to compare them after composing further to `Y`.
    refine pullback.hom_ext (by simp) (perfection_hom_ext ?_)
    simp [pullback.condition]

/-- The inverse of the isomorphism `X^perf ≅ (X ×_Y Y^perf)^perf` is the perfection of the
projection `X ×_Y Y^perf ⟶ X`. -/
theorem perfectionIsoPerfectionPullback_inv :
    (f.perfectionIsoPerfectionPullback p hX hY).inv =
      (pullback.fst f (Y.fromPerfection p hY)).perfection p
        (natCast_eq_zero_of_hom (pullback.fst _ _) hX) hX :=
  (rfl)

/-- The isomorphism `X^perf ≅ (X ×_Y Y^perf)^perf` followed by the structure morphism of the
perfection of `X ×_Y Y^perf` is the comparison morphism `X^perf ⟶ X ×_Y Y^perf`. -/
@[reassoc (attr := simp)]
theorem perfectionIsoPerfectionPullback_hom_fromPerfection :
    (f.perfectionIsoPerfectionPullback p hX hY).hom ≫
        (pullback f (Y.fromPerfection p hY)).fromPerfection p
          (natCast_eq_zero_of_hom (pullback.fst _ _) hX) =
      f.perfectionToPullback p hX hY :=
  homPerfectionEquiv_symm_comp _

/-- The inverse of the isomorphism `X^perf ≅ (X ×_Y Y^perf)^perf` followed by the comparison
morphism `X^perf ⟶ X ×_Y Y^perf` is the structure morphism of the perfection of `X ×_Y Y^perf`. -/
@[reassoc (attr := simp)]
theorem perfectionIsoPerfectionPullback_inv_perfectionToPullback :
    (f.perfectionIsoPerfectionPullback p hX hY).inv ≫ f.perfectionToPullback p hX hY =
      (pullback f (Y.fromPerfection p hY)).fromPerfection p
        (natCast_eq_zero_of_hom (pullback.fst _ _) hX) := by
  rw [Iso.inv_comp_eq, perfectionIsoPerfectionPullback_hom_fromPerfection]

/-- The inverse of the isomorphism `X^perf ≅ (X ×_Y Y^perf)^perf` followed by the structure
morphism of the perfection of `X` is the structure morphism of the perfection of `X ×_Y Y^perf`
followed by the projection to `X`. -/
@[reassoc (attr := simp)]
theorem perfectionIsoPerfectionPullback_inv_fromPerfection :
    (f.perfectionIsoPerfectionPullback p hX hY).inv ≫ X.fromPerfection p hX =
      (pullback f (Y.fromPerfection p hY)).fromPerfection p
        (natCast_eq_zero_of_hom (pullback.fst _ _) hX) ≫ pullback.fst _ _ := by
  rw [← f.perfectionToPullback_fst p hX hY,
    perfectionIsoPerfectionPullback_inv_perfectionToPullback_assoc]

/-- The perfection of the projection `X ×_Y Y^perf ⟶ X` is an isomorphism. -/
instance isIso_perfection_pullbackFst (hP : (p : Γ(pullback f (Y.fromPerfection p hY), ⊤)) = 0) :
    IsIso ((pullback.fst f (Y.fromPerfection p hY)).perfection p hP hX) :=
  (isPullback_perfection p hX (natCast_perfection_eq_zero Y p hY)
    (IsPullback.of_hasPullback f (Y.fromPerfection p hY)) hP hY).isIso_fst_of_isIso

/-- **The perfection of `X` is a universal homeomorphism onto `X ×_Y Y^perf`.** The comparison
morphism `X^perf ⟶ X ×_Y Y^perf` is the structure morphism of the perfection of `X ×_Y Y^perf`, up
to isomorphism. -/
instance isUniversalHomeomorphism_perfectionToPullback :
    IsUniversalHomeomorphism (f.perfectionToPullback p hX hY) := by
  rw [← perfectionIsoPerfectionPullback_hom_fromPerfection]
  infer_instance

/-- The comparison morphism `X^perf ⟶ X ×_Y Y^perf` is an isomorphism exactly when the base change
`X ×_Y Y^perf` of `f` along the perfection of `Y` is perfect. -/
theorem isIso_perfectionToPullback_iff :
    IsIso (f.perfectionToPullback p hX hY) ↔ IsPerfect (pullback f (Y.fromPerfection p hY)) p := by
  refine ⟨fun _ ↦ IsPerfect.of_etale (inv (f.perfectionToPullback p hX hY)), fun _ ↦ ?_⟩
  rw [← perfectionIsoPerfectionPullback_hom_fromPerfection]
  infer_instance

/-- If the base change `X ×_Y Y^perf` is perfect, the comparison morphism `X^perf ⟶ X ×_Y Y^perf`
is an isomorphism. -/
instance isIso_perfectionToPullback_of_isPerfect
    [IsPerfect (pullback f (Y.fromPerfection p hY)) p] :
    IsIso (f.perfectionToPullback p hX hY) :=
  (f.isIso_perfectionToPullback_iff p hX hY).2 ‹_›

/-- The perfection square of `f` is cartesian exactly when the comparison morphism
`X^perf ⟶ X ×_Y Y^perf` is an isomorphism. -/
theorem isIso_perfectionToPullback_iff_isPullback :
    IsIso (f.perfectionToPullback p hX hY) ↔
      IsPullback (X.fromPerfection p hX) (f.perfection p hX hY) f (Y.fromPerfection p hY) := by
  refine ⟨fun _ ↦ .of_iso_pullback ⟨(f.perfection_fromPerfection p hX hY).symm⟩
    (asIso (f.perfectionToPullback p hX hY)) (by simp) (by simp), fun h ↦ ?_⟩
  rw [show f.perfectionToPullback p hX hY = h.isoPullback.hom from
    pullback.hom_ext (by simp) (by simp)]
  infer_instance

/-- **The perfection square of `f` is cartesian exactly when `X ×_Y Y^perf` is perfect.** -/
theorem isPullback_perfection_iff :
    IsPullback (X.fromPerfection p hX) (f.perfection p hX hY) f (Y.fromPerfection p hY) ↔
      IsPerfect (pullback f (Y.fromPerfection p hY)) p :=
  (f.isIso_perfectionToPullback_iff_isPullback p hX hY).symm.trans
    (f.isIso_perfectionToPullback_iff p hX hY)

/-- For an étale morphism `f`, the comparison morphism `X^perf ⟶ X ×_Y Y^perf` is an isomorphism,
since `X ×_Y Y^perf` is étale over the perfect scheme `Y^perf`, hence perfect. -/
instance isIso_perfectionToPullback_of_etale [Etale f] :
    IsIso (f.perfectionToPullback p hX hY) :=
  (f.isIso_perfectionToPullback_iff p hX hY).2 (IsPerfect.of_etale (pullback.snd _ _))

/-- **The perfection square of an étale morphism is cartesian**: for `f : X ⟶ Y` étale, the
perfection `X^perf` is the base change `X ×_Y Y^perf`, with projections `X^perf ⟶ X` and `f^perf`.
Bhatt–Scholze 2017, proof of Lemma 3.4 (xi). -/
theorem isPullback_perfection_of_etale [Etale f] :
    IsPullback (X.fromPerfection p hX) (f.perfection p hX hY) f (Y.fromPerfection p hY) :=
  (f.isIso_perfectionToPullback_iff_isPullback p hX hY).1 inferInstance

/-- **The perfection preserves properties of morphisms stable under base change and composition
that hold for universal homeomorphisms.** The perfection of `f` is the universal homeomorphism
`X^perf ⟶ X ×_Y Y^perf` followed by the base change of `f` along `Y^perf ⟶ Y`. -/
theorem perfection_mem_of_isUniversalHomeomorphism_le (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] (hP : @IsUniversalHomeomorphism ≤ P)
    (hf : P f) : P (f.perfection p hX hY) := by
  rw [← perfectionToPullback_snd]
  exact P.comp_mem _ _ (hP _ _ _ inferInstance) (P.pullback_snd _ _ hf)

/-! The following instances are the forward direction of Bhatt–Scholze 2017, Lemma 3.4 (i)–(vii),
as special cases of `perfection_mem_of_isUniversalHomeomorphism_le`. -/

instance [QuasiCompact f] : QuasiCompact (f.perfection p hX hY) :=
  f.perfection_mem_of_isUniversalHomeomorphism_le p hX hY @QuasiCompact
    (fun _ _ _ _ ↦ inferInstance) ‹_›

instance [QuasiSeparated f] : QuasiSeparated (f.perfection p hX hY) :=
  f.perfection_mem_of_isUniversalHomeomorphism_le p hX hY @QuasiSeparated
    (fun _ _ _ _ ↦ inferInstance) ‹_›

instance [IsAffineHom f] : IsAffineHom (f.perfection p hX hY) :=
  -- Instance search does not reach this parent of Mathlib's `IsMultiplicative @IsAffineHom`.
  have : MorphismProperty.IsStableUnderComposition @IsAffineHom :=
    ⟨fun _ _ _ _ ↦ inferInstance⟩
  f.perfection_mem_of_isUniversalHomeomorphism_le p hX hY @IsAffineHom
    (fun _ _ _ _ ↦ inferInstance) ‹_›

instance [IsSeparated f] : IsSeparated (f.perfection p hX hY) :=
  f.perfection_mem_of_isUniversalHomeomorphism_le p hX hY @IsSeparated
    (fun _ _ _ _ ↦ inferInstance) ‹_›

instance [IsIntegralHom f] : IsIntegralHom (f.perfection p hX hY) :=
  f.perfection_mem_of_isUniversalHomeomorphism_le p hX hY @IsIntegralHom
    (fun _ _ _ _ ↦ inferInstance) ‹_›

instance [UniversallyClosed f] : UniversallyClosed (f.perfection p hX hY) :=
  f.perfection_mem_of_isUniversalHomeomorphism_le p hX hY @UniversallyClosed
    (fun _ _ _ _ ↦ inferInstance) ‹_›

instance [IsUniversalHomeomorphism f] : IsUniversalHomeomorphism (f.perfection p hX hY) :=
  f.perfection_mem_of_isUniversalHomeomorphism_le p hX hY @IsUniversalHomeomorphism le_rfl ‹_›

/-- The perfection of an étale morphism is étale (Bhatt–Scholze 2017, Lemma 3.4 (xi)). -/
instance [Etale f] : Etale (f.perfection p hX hY) := by
  rw [← perfectionToPullback_snd]
  infer_instance

/-- The perfection of an open immersion is an open immersion (Bhatt–Scholze 2017, Lemma 3.4
(ix)). -/
instance [IsOpenImmersion f] : IsOpenImmersion (f.perfection p hX hY) := by
  rw [← perfectionToPullback_snd]
  infer_instance

/-- On the charts of the perfections over affine opens `V` of `X` and `U` of `Y` with
`V ≤ f ⁻¹ᵁ U`, the perfection of `f` is the spectrum of the map of colimit perfections induced by
`Γ(Y, U) ⟶ Γ(X, V)`. When `V = f ⁻¹ᵁ U` this square is cartesian, see
`AlgebraicGeometry.Scheme.Hom.isPullback_perfection_app`. -/
@[reassoc]
theorem perfectionCover_f_perfection (U : Y.AffineZariskiSite) (V : X.AffineZariskiSite)
    (e : V.val ≤ f ⁻¹ᵁ U.val) :
    (X.perfectionCover p hX).f V ≫ f.perfection p hX hY =
      Spec.map (CommRingCat.ofHom (ColimitPerfection.map (natCast_app_eq_zero hY U.val)
        (natCast_app_eq_zero hX V.val) (f.appLE U.val V.val e).hom)) ≫
        (Y.perfectionCover p hY).f U := by
  let φ := CommRingCat.ofHom (ColimitPerfection.map
    (natCast_app_eq_zero hY U.val) (natCast_app_eq_zero hX V.val) (f.appLE U.val V.val e).hom)
  refine @Scheme.perfection_hom_ext Y p _ hY _
    (isPerfect_Spec_colimitPerfection (natCast_app_eq_zero hX V.val)) _ _ ?_
  have happ : Spec.map (f.appLE U.val V.val e) ≫ U.property.fromSpec = V.property.fromSpec ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f U.property V.property e
  have hmap : (Y.toPerfectionPresheaf p hY).app (op U.val) ≫ φ =
      f.appLE U.val V.val e ≫ (X.toPerfectionPresheaf p hX).app (op V.val) := by
    apply CommRingCat.hom_ext
    simp only [toPerfectionPresheaf_app]
    exact ColimitPerfection.map_comp_of _ (f.appLE U.val V.val e).hom
  have hspec : Spec.map ((X.toPerfectionPresheaf p hX).app (op V.val)) ≫
      V.property.fromSpec ≫ f =
      Spec.map φ ≫ Spec.map ((Y.toPerfectionPresheaf p hY).app (op U.val)) ≫
        U.property.fromSpec := by
    rw [← happ, ← Spec.map_comp_assoc]
    exact (congrArg (fun ψ ↦ Spec.map ψ ≫ U.property.fromSpec) hmap.symm).trans
      (Spec.map_comp_assoc _ _ _)
  -- Apply the chart equations directly, since rewriting can abstract the cover's index type.
  have hleft := (Category.assoc _ _ _).trans
    (congrArg ((X.perfectionCover p hX).f V ≫ ·) (f.perfection_fromPerfection p hX hY))
  have hright := (Category.assoc _ _ _).trans
    (congrArg (Spec.map φ ≫ ·) (Y.perfectionCover_f_fromPerfection p hY U))
  exact hleft.trans ((X.perfectionCover_f_fromPerfection_assoc p hX V f).trans
    (hspec.trans hright.symm))

/-- Over an affine open of the target with affine preimage, the perfection of a morphism is
the spectrum of the map of colimit perfections on sections. -/
theorem isPullback_perfection_app (U : Y.AffineZariskiSite)
    (hU : IsAffineOpen (f ⁻¹ᵁ U.val)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (ColimitPerfection.map (natCast_app_eq_zero hY U.val)
        (natCast_app_eq_zero (natCast_eq_zero_of_hom f hY) (f ⁻¹ᵁ U.val)) (f.app U.val).hom)))
      ((X.perfectionCover p (natCast_eq_zero_of_hom f hY)).f ⟨f ⁻¹ᵁ U.val, hU⟩)
      ((Y.perfectionCover p hY).f U) (f.perfection p (natCast_eq_zero_of_hom f hY) hY) := by
  have hX := natCast_eq_zero_of_hom f hY
  let V : X.AffineZariskiSite := ⟨f ⁻¹ᵁ U.val, hU⟩
  let φ := CommRingCat.ofHom (ColimitPerfection.map
    (natCast_app_eq_zero hY U.val) (natCast_app_eq_zero hX V.val) (f.app U.val).hom)
  refine @IsOpenImmersion.isPullback _ _ (X.perfection p hX) (Y.perfection p hY)
    (Spec.map φ) ((X.perfectionCover p hX).f V) ((Y.perfectionCover p hY).f U)
    (f.perfection p hX hY)
    (X.isOpenImmersion_perfectionCover_f p hX V) (Y.isOpenImmersion_perfectionCover_f p hY U) ?_ ?_
  · have h := f.perfectionCover_f_perfection p hX hY U V le_rfl
    simp only [V, Scheme.Hom.appLE_eq_app] at h
    exact h
  · calc
      _ = f.perfection p hX hY ⁻¹ᵁ (Y.fromPerfection p hY ⁻¹ᵁ U.val) :=
        congrArg (f.perfection p hX hY ⁻¹ᵁ ·) (Y.fromPerfection_preimage p hY U).symm
      _ = (X.fromPerfection p hX ≫ f) ⁻¹ᵁ U.val := by
        simp only [← Scheme.Hom.comp_preimage, perfection_fromPerfection]
      _ = X.fromPerfection p hX ⁻¹ᵁ V.val := Scheme.Hom.comp_preimage _ _ _
      _ = _ := X.fromPerfection_preimage p hX V

/-- The perfection of a closed immersion is a closed immersion
(Bhatt–Scholze 2017, Lemma 3.4 (viii)). -/
instance isClosedImmersion_perfection [IsClosedImmersion f] :
    IsClosedImmersion (f.perfection p (natCast_eq_zero_of_hom f hY) hY) := by
  refine IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion)
    (Y.perfectionCover p hY) fun U ↦ ?_
  have hs := f.isPullback_perfection_app p hY U (U.property.preimage f)
  have hsurj := ColimitPerfection.map_surjective (natCast_app_eq_zero hY U.val)
    (natCast_app_eq_zero (natCast_eq_zero_of_hom f hY) (f ⁻¹ᵁ U.val))
    (f.app_surjective U.val U.property)
  have hc := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom _) hsurj
  rw [← hs.flip.isoPullback_hom_snd] at hc
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsClosedImmersion : MorphismProperty Scheme)
    hs.flip.isoPullback.hom _).mp hc

/-- The perfection of an immersion is an immersion (Bhatt–Scholze 2017, Lemma 3.4 (x)). The
converse fails: the perfection of `Spec 𝔽_p[ε]/(ε²) ⟶ Spec 𝔽_p` is an isomorphism. -/
instance isImmersion_perfection [IsImmersion f] : IsImmersion (f.perfection p hX hY) := by
  have hU : (p : Γ(f.coborderRange, ⊤)) = 0 := natCast_eq_zero_of_hom f.coborderRange.ι hY
  -- An immersion is a closed immersion followed by an open immersion.
  have h : f.liftCoborder.perfection p hX hU ≫ f.coborderRange.ι.perfection p hU hY =
      f.perfection p hX hY := by
    rw [← perfection_comp]
    congr 1
    exact f.liftCoborder_ι
  rw [← h]
  infer_instance

/-- **Reduced closed subschemes of the perfection are perfections.** Every closed immersion from a
reduced scheme `Z` to the perfection of `X` is, up to an isomorphism of its source, the perfection
of a closed immersion to `X`, for instance of the scheme-theoretic image of `Z` in `X`. -/
theorem exists_isClosedImmersion_comp_perfection_eq {Z : Scheme.{u}} [IsReduced Z]
    {hX : (p : Γ(X, ⊤)) = 0} (i : Z ⟶ X.perfection p hX) [IsClosedImmersion i] :
    ∃ (Z₀ : Scheme.{u}) (j : Z₀ ⟶ X) (_ : IsClosedImmersion j)
      (e : Z ≅ Z₀.perfection p (natCast_eq_zero_of_hom j hX)),
      e.hom ≫ j.perfection p (natCast_eq_zero_of_hom j hX) hX = i := by
  let π := X.fromPerfection p hX
  let g := i ≫ π
  have hg := natCast_eq_zero_of_hom g.imageι hX
  have : IsReduced (g.image.perfection p hg) := IsPerfect.isReduced (p := p)
  -- The two closed immersions have the same image in `X`, so the same image in the perfection.
  refine ⟨g.image, g.imageι, inferInstance,
    i.exists_iso_comp_eq_of_range_eq (g.imageι.perfection p hg hX) (π.injective.image_injective ?_)⟩
  have hrange : Set.range (g.image.fromPerfection p hg ≫ g.imageι) = Set.range g := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp,
      (g.image.fromPerfection p hg).surjective.range_comp, g.range_imageι_of_isReduced,
      g.isClosedMap.isClosed_range.closure_eq]
  simp_rw [← Set.range_comp, ← TopCat.coe_comp, ← Scheme.Hom.comp_base]
  rw [perfection_fromPerfection, hrange]

/-! ### Properties reflected by the perfection -/

/-- **The perfection reflects properties of morphisms that hold for universal homeomorphisms, are
stable under composition and descend along universal homeomorphisms**, in the sense that `P g`
follows from `P (π ≫ g)` whenever `π` lies in a class `W` of morphisms containing the universal
homeomorphisms. Since both structure morphisms of the perfections are universal homeomorphisms and
`f^perf ≫ (Y^perf ⟶ Y) = (X^perf ⟶ X) ≫ f`, the property passes from `f^perf` to
`(X^perf ⟶ X) ≫ f`, and then descends to `f`. -/
theorem of_perfection_mem (P W : MorphismProperty Scheme.{u}) [P.IsStableUnderComposition]
    [P.HasOfPrecompProperty W] (hP : @IsUniversalHomeomorphism ≤ P)
    (hW : @IsUniversalHomeomorphism ≤ W) (h : P (f.perfection p hX hY)) : P f := by
  refine P.of_precomp (W' := W) (X.fromPerfection p hX) f (hW _ _ _ inferInstance) ?_
  rw [← perfection_fromPerfection f p hX hY]
  exact P.comp_mem _ _ h (hP _ _ _ inferInstance)

/-- **A property of morphisms holds for `f` exactly when it holds for its perfection**, provided it
holds for universal homeomorphisms, is stable under base change and composition, and descends along
a class `W` of morphisms containing the universal homeomorphisms. -/
theorem perfection_mem_iff (P W : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    [P.IsStableUnderComposition] [P.HasOfPrecompProperty W] (hP : @IsUniversalHomeomorphism ≤ P)
    (hW : @IsUniversalHomeomorphism ≤ W) :
    P (f.perfection p hX hY) ↔ P f :=
  ⟨f.of_perfection_mem p hX hY P W hP hW,
    f.perfection_mem_of_isUniversalHomeomorphism_le p hX hY P hP⟩

/-- The perfection of `f` is quasi-compact exactly when `f` is (Bhatt–Scholze 2017, Lemma 3.4
(i)). -/
@[simp]
theorem quasiCompact_perfection_iff : QuasiCompact (f.perfection p hX hY) ↔ QuasiCompact f :=
  f.perfection_mem_iff p hX hY @QuasiCompact @Surjective (fun _ _ _ _ ↦ inferInstance)
    fun _ _ _ _ ↦ inferInstance

/-- The perfection of `f` is quasi-separated exactly when `f` is (Bhatt–Scholze 2017, Lemma 3.4
(ii)). -/
@[simp]
theorem quasiSeparated_perfection_iff :
    QuasiSeparated (f.perfection p hX hY) ↔ QuasiSeparated f :=
  f.perfection_mem_iff p hX hY @QuasiSeparated (@QuasiCompact ⊓ @Surjective)
    (fun _ _ _ _ ↦ inferInstance) fun _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩

/-- The perfection of `f` is separated exactly when `f` is (Bhatt–Scholze 2017, Lemma 3.4 (iv)). -/
@[simp]
theorem isSeparated_perfection_iff : IsSeparated (f.perfection p hX hY) ↔ IsSeparated f :=
  f.perfection_mem_iff p hX hY @IsSeparated (@UniversallyClosed ⊓ @Surjective)
    (fun _ _ _ _ ↦ inferInstance) fun _ _ _ _ ↦ ⟨inferInstance, inferInstance⟩

/-- The perfection of `f` is universally closed exactly when `f` is (Bhatt–Scholze 2017,
Lemma 3.4 (vi)). -/
@[simp]
theorem universallyClosed_perfection_iff :
    UniversallyClosed (f.perfection p hX hY) ↔ UniversallyClosed f :=
  f.perfection_mem_iff p hX hY @UniversallyClosed @Surjective (fun _ _ _ _ ↦ inferInstance)
    fun _ _ _ _ ↦ inferInstance

/-- The perfection of `f` is universally injective exactly when `f` is. -/
@[simp]
theorem universallyInjective_perfection_iff :
    UniversallyInjective (f.perfection p hX hY) ↔ UniversallyInjective f :=
  f.perfection_mem_iff p hX hY @UniversallyInjective @Surjective (fun _ _ _ _ ↦ inferInstance)
    fun _ _ _ _ ↦ inferInstance

/-- The perfection of `f` is surjective exactly when `f` is. -/
@[simp]
theorem surjective_perfection_iff : Surjective (f.perfection p hX hY) ↔ Surjective f :=
  -- Instance search finds neither this parent of Mathlib's `IsMultiplicative @Surjective` nor
  -- Mathlib's `HasOfPrecompProperty @Surjective P`, even with the universe fixed.
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    ⟨fun _ _ _ _ ↦ inferInstance⟩
  have : MorphismProperty.HasOfPrecompProperty @Surjective.{u} @Surjective.{u} :=
    ⟨fun π g _ _ ↦ .of_comp π g⟩
  f.perfection_mem_iff p hX hY @Surjective.{u} @Surjective.{u} (fun _ _ _ _ ↦ inferInstance)
    fun _ _ _ _ ↦ inferInstance

/-- The perfection of a surjective morphism is surjective. -/
instance surjective_perfection [Surjective f] : Surjective (f.perfection p hX hY) :=
  (f.surjective_perfection_iff p hX hY).2 ‹_›

/-- The perfection of `f` is a universal homeomorphism exactly when `f` is (Bhatt–Scholze 2017,
Lemma 3.4 (vii)). -/
@[simp]
theorem isUniversalHomeomorphism_perfection_iff :
    IsUniversalHomeomorphism (f.perfection p hX hY) ↔ IsUniversalHomeomorphism f :=
  f.perfection_mem_iff p hX hY @IsUniversalHomeomorphism @Surjective le_rfl
    fun _ _ _ _ ↦ inferInstance

/-- The perfection of `f` is geometrically connected exactly when `f` is. -/
@[simp]
theorem geometricallyConnected_perfection_iff :
    GeometricallyConnected (f.perfection p hX hY) ↔ GeometricallyConnected f := by
  -- Geometrically connected morphisms do not compose in general, so `perfection_mem_iff` does not
  -- apply. Instead, cancel the universal homeomorphism `X^perf ⟶ X ×_Y Y^perf` and descend along
  -- the surjective morphism `Y^perf ⟶ Y`.
  rw [← perfectionToPullback_snd, TauCeti.geometricallyConnected_comp_iff]
  exact MorphismProperty.pullback_snd_iff (P := @GeometricallyConnected) (Q := @Surjective)
    inferInstance

instance [GeometricallyConnected f] : GeometricallyConnected (f.perfection p hX hY) :=
  (f.geometricallyConnected_perfection_iff p hX hY).mpr ‹_›

end Hom

end Functoriality

end

end AlgebraicGeometry.Scheme

/-! ### Checks -/

namespace AlgebraicGeometry.Scheme

open TauCeti.AlgebraicGeometry

variable {p : ℕ} [Fact p.Prime]

/-- The perfection `Spec 𝔽_p[t^{1/p^∞}] ⟶ 𝔸¹_{𝔽_p}` of the affine line is a universal
homeomorphism. -/
example : IsUniversalHomeomorphism
    (Spec.map (CommRingCat.ofHom (PerfectClosure.of (ZMod p)[X] p))) :=
  inferInstance

/-- The perfection of the affine line is not an isomorphism, since `𝔸¹_{𝔽_p}` is not perfect. -/
example : ¬ IsIso (Spec.map (CommRingCat.ofHom (PerfectClosure.of (ZMod p)[X] p))) := fun _ ↦
  not_isPerfect_Spec_polynomial (p := p) (ZMod p)
    (IsPerfect.of_etale (inv (Spec.map (CommRingCat.ofHom (PerfectClosure.of (ZMod p)[X] p)))))

/-- Every morphism from a perfect scheme to the affine line `𝔸¹_{𝔽_p}` lifts uniquely to its
perfection. -/
example (Y : Scheme.{0}) [IsPerfect Y p] :
    Function.Bijective fun f : Y ⟶ Spec (.of (PerfectClosure (ZMod p)[X] p)) ↦
      f ≫ Spec.map (CommRingCat.ofHom (PerfectClosure.of (ZMod p)[X] p)) :=
  have : IsPRadical (CommRingCat.ofHom (PerfectClosure.of (ZMod p)[X] p)).hom p :=
    PerfectClosure.isPRadical _ p
  IsPerfect.bijective_comp_SpecMap _ Y (CharP.cast_eq_zero _ p)

/-- The perfection of the affine line `𝔸¹_{𝔽_p}` is not an isomorphism onto it, since the perfection
is perfect and `𝔸¹_{𝔽_p}` is not. -/
example : ¬ IsIso ((Spec (.of (ZMod p)[X])).fromPerfection p
    (by rw [← map_natCast (ΓSpecIso (.of (ZMod p)[X])).inv.hom, CharP.cast_eq_zero, map_zero])) :=
  fun _ ↦ not_isPerfect_Spec_polynomial (p := p) (ZMod p)
    (IsPerfect.of_etale (inv ((Spec (.of (ZMod p)[X])).fromPerfection p _)))

end AlgebraicGeometry.Scheme
