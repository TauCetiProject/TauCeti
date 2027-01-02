/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.RingTheory.Ideal.Pointwise
public import TauCeti.AlgebraicGeometry.Restrict
public import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Scheme.AffineChart
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Mono
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Localization.Tower

/-!
# Affine schemes: the spectrum, fixed points, and actions on global sections

For an affine scheme `X`, Mathlib's `AlgebraicGeometry.Scheme.isoSpec` is the isomorphism
`X ≅ Spec Γ(X, ⊤)`. This file computes the map of global sections of its inverse: it is the
inverse of Mathlib's `AlgebraicGeometry.Scheme.ΓSpecIso`. It is the scheme-level companion of
Mathlib's `AlgebraicGeometry.IsAffineOpen.isoSpec_inv_appTop` for an affine open.

Through this isomorphism, the scheme-theoretic fixed locus of an endomorphism `f` of `X` is the
closed subscheme cut out by the elements `f^*(a) - a` of `Γ(X, ⊤)`. Hence these elements generate
the unit ideal exactly when `f` fixes no point of `X` with values in a nonempty scheme. This is the
form in which a free action of a finite group on an affine scheme enters the theory of invariant
quotients (`TauCeti.AffineInvariantQuotient.etale_projection`), once the group acts on `Γ(X, ⊤)` by
pullback along inverses (`AlgebraicGeometry.Scheme.globalSectionsMulSemiringAction`).

Morphisms into an affine scheme, or more generally a quasi-affine one, are determined by their
effect on global sections. So if
`j : P ⟶ Q` induces an isomorphism on global sections, as `X ⟶ Spec Γ(X, ⊤)` does, every morphism
from `P` to an affine scheme extends uniquely along `j`
(`AlgebraicGeometry.Scheme.Hom.precompEquivOfIsIsoAppTop`). If `j` is surjective, this holds for
morphisms to every open subscheme of an affine scheme
(`AlgebraicGeometry.Scheme.Hom.existsUnique_comp_eq_of_isOpenImmersion`). Over an affine base
`S`, base change along `j : T ⟶ S` is bijective on morphisms `Y ⟶ Y'` into an affine `Y'` whenever
it does not change the global sections of `Y`.

It also shows that for a compatible tower `R → B ↪ R_a`, localizing `B` at `a` gives `R_a`,
so `Spec B ⟶ Spec R` is an isomorphism over the basic open `D(a)`. The map from `R` need not
be injective. This is the local reason why an affine blowup changes nothing away from its center.

A scheme `V` affine over a quasi-compact open `U` of `Spec R` is recovered from an `R`-algebra `B`
as the restriction of `Spec B` to `U` once `B` agrees with `Γ(V, ⊤)` on each basic open `D(r)`
of a cover of `U`, that is, after inverting `r`. Unlike the pushout criterion, this asks for no
description of `Γ(V, ⊤)` in terms of `Γ(U, ⊤)` and `B`. It identifies a finite étale cover of a
punctured spectrum with the restriction of an algebra built by formal glueing.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.precompEquivOfIsIsoAppTop`: for `j : P ⟶ Q` inducing an
  isomorphism on global sections and an affine scheme `Z`, precomposition with `j` is a bijection
  `(Q ⟶ Z) ≃ (P ⟶ Z)`; injectivity is `AlgebraicGeometry.Scheme.Hom.eq_of_comp_eq_of_mono_appTop`.
* `AlgebraicGeometry.Scheme.globalSectionsMulSemiringAction`: a group acting on a scheme `X` acts on
  `Γ(X, ⊤)` by `g • a = (σ g⁻¹)^*(a)`.
* `AlgebraicGeometry.Scheme.stalkFromSpecTopAlgEquiv`: for an affine scheme `Z` and a prime ideal
  `M` of `Γ(Z, ⊤)`, the canonical `Γ(Z, ⊤)`-algebra isomorphism between `Localization.AtPrime M` and
  the stalk at the point of `Z` corresponding to `M`.

## Main results

* `AlgebraicGeometry.Scheme.isoSpec_inv_appTop`: the global sections of `X.isoSpec.inv` are
  `(Scheme.ΓSpecIso Γ(X, ⊤)).inv`.
* `AlgebraicGeometry.ext_of_isQuasiAffine`,
  `AlgebraicGeometry.Scheme.Hom.exists_comp_eq_and_appTop_eq`: morphisms into a quasi-affine scheme
  are determined by their effect on global sections, and for `f : V ⟶ U` affine with `U`
  quasi-affine, morphisms `S ⟶ V` over `U` are the ring maps `Γ(V, ⊤) ⟶ Γ(S, ⊤)` compatible with
  the maps from `Γ(U, ⊤)`.
* `AlgebraicGeometry.Scheme.Hom.eq_of_section_comp_eq`: if `s : P ⟶ T` induces an isomorphism on
  global sections, morphisms from `P` to an affine scheme, or more generally to a scheme `Z` with
  `Z ⟶ Spec Γ(Z, ⊤)` a monomorphism, are determined by their values at a section of `s`.
* `CategoryTheory.IsPullback.isPushout_appTop_of_mono_toSpecΓ`: the global sections of the fibre
  product of two affine schemes over a scheme `Z` with `Z ⟶ Spec Γ(Z, ⊤)` a monomorphism, for
  instance a quasi-affine one, are the tensor product of the global sections.
* `AlgebraicGeometry.Scheme.stalkFromSpecTopAlgEquiv`: on an affine scheme `Z`, the canonical
  `Γ(Z, ⊤)`-algebra isomorphism between `Localization.AtPrime M` and the stalk at a prime `M` of
  `Γ(Z, ⊤)`.
* `AlgebraicGeometry.bijective_algebraMap_Spec_top`,
  `AlgebraicGeometry.Spec_map_algebraMap_Spec_top`: the structure map `R → Γ(Spec R, ⊤)` is
  bijective, and `Spec` of it is the inclusion of the affine open `⊤`.
* `AlgebraicGeometry.IsAffineOpen.fromSpec_comp_eq_SpecMap`: on an affine open `U` of `X`, a
  morphism `X ⟶ Spec R` restricted along `Spec Γ(X, U) ⟶ X` is the spectrum of the ring map
  `R → Γ(X, U)` it induces.
* `AlgebraicGeometry.IsAffineOpen.isOpenImmersion_SpecMap_presheaf_map`: for affine opens
  `V ≤ U`, restriction induces an open immersion `Spec Γ(X, V) ⟶ Spec Γ(X, U)`.
* `AlgebraicGeometry.IsAffineOpen.SpecMap_presheaf_map_comp_isoSpec_inv` and
  `AlgebraicGeometry.IsAffineOpen.isPullback_SpecMap_presheaf_map_isoSpec_inv`: for affine opens
  `V ≤ U`, restriction `Spec Γ(X, V) ⟶ Spec Γ(X, U)` corresponds to the inclusion `V ⟶ U`.
* `AlgebraicGeometry.IsAffineOpen.exists_SpecMap_comp_fromSpec_eq`: a morphism `Spec R ⟶ X` with
  image in an affine open `U` is the spectrum of a ring map `Γ(X, U) ⟶ R` followed by
  `Spec Γ(X, U) ⟶ X`.
* `AlgebraicGeometry.IsAffineOpen.exists_SpecMap_comp_fromSpec_eq_of_comp_eq`: the same conclusion
  when the morphism factors through `Spec Γ(X, U)` after composition with a surjective morphism.
* `AlgebraicGeometry.Scheme.Hom.toSpecΓ_SpecMap_appLE_fromSpec`: a morphism `f : Y ⟶ X` with image
  in an affine open `U` is `Y ⟶ Spec Γ(Y, ⊤) ⟶ Spec Γ(X, U) ⟶ X`, the middle map being induced by
  `f`.
* `AlgebraicGeometry.Scheme.Opens.ΓSpecIso_inv_comp_toSpecΓ_appLE`: on an open `U` of `X`, the
  morphism `U ⟶ Spec Γ(X, U)` induces restriction of functions on the sections over opens of `U`.
* `AlgebraicGeometry.Scheme.Hom.ΓSpecIso_inv_comp_resLE_isoSpec_appLE`: the map `Γ(B, V) ⟶ Γ(U, T)`
  induced by the structure morphism of an open subscheme `U` of `Z` over an affine open `V` of `B`
  is `k.appLE` followed by restriction to `T`.
* `AlgebraicGeometry.Scheme.ΓSpecIso_appIso_hom_map_eq_restrict`: for open immersions
  `ι : Spec A ⟶ X` and `Spec.map φ`, reading a function on the image of `ι` in `A` and mapping it
  along `φ` is restricting it to the image of `Spec A'` and reading it in `A'`.
* `AlgebraicGeometry.Scheme.ΓSpecIso_appIso_hom_appLE`: for an open immersion `ι : Spec A ⟶ X`
  over `Spec R` given by `φ : R ⟶ A`, a function pulled back from `Spec R` reads as its image
  under `φ` in `A`.
* `AlgebraicGeometry.Scheme.isBasis_range_affineOpens`: affine opens form a basis.
* `AlgebraicGeometry.Scheme.Hom.isBasis_range_affineOpens_le_preimage`: for `g : S' ⟶ S`, the
  affine opens of `S'` lying over affine opens of `S` form a basis.
* `AlgebraicGeometry.Scheme.Hom.isBasis_range_affineOpens_le_preimage_le_preimage`: for
  `h : S'' ⟶ S'` and `g : S' ⟶ S`, the affine opens of `S''` lying over an affine open of `S'`
  which itself lies over an affine open of `S` form a basis.
* `CategoryTheory.CommSq.isBasis_range_affineOpens_le_preimage`: for a commutative square
  `t ≫ r = l ≫ b`, the affine opens lying over affine opens of both sides of the square, which lie
  over a common affine open of its corner, form a basis.
* `CategoryTheory.CommSq.commSq_resLE_preimage`: in a commutative square of schemes, the map
  from the preimage of an open `V` of `Y'` to the preimage of an open `U` of `Y` with `V ≤ g⁻¹ U`
  lies over `Spec Γ(Y', V) ⟶ Spec Γ(Y, U)`.
* `CategoryTheory.IsPullback.isPullback_resLE_preimage`: in a cartesian square of schemes, the
  preimage of an affine open `V` of `Y'` lying over an affine open `U` of `Y` is the base change of
  the preimage of `U` along `Spec Γ(Y', V) ⟶ Spec Γ(Y, U)`.
* `AlgebraicGeometry.Scheme.Hom.isBasis_range_preimage_affineOpens_of_isInducing`: for an inducing
  morphism, the preimages of affine opens in the target form a basis for the source.
* `AlgebraicGeometry.Scheme.toSpecΓ_apply_asIdeal_eq_smul`: for this action, the prime ideal of
  `Γ(X, ⊤)` at the point `σ g x` is the translate by `g` of the prime ideal at `x`.
* `AlgebraicGeometry.Scheme.Hom.span_range_appTop_sub_eq_top_iff`: for an endomorphism `f` of an
  affine scheme, the elements `f^*(a) - a` generate the unit ideal if and only if every point of
  `X` fixed by `f` has values in an empty scheme.
* `AlgebraicGeometry.isIso_SpecMap_morphismRestrict_basicOpen_iff`: a spectral map is an
  isomorphism over a basic open exactly when the corresponding localization map is bijective.
* `AlgebraicGeometry.isIso_SpecMap_morphismRestrict_basicOpen_of_injective`: for an `R`-algebra `B`
  embedded in a localization of `R` away from `a`, the morphism `Spec B ⟶ Spec R` restricts to an
  isomorphism over `D(a)`.
* `AlgebraicGeometry.IsAffineOpen.basicOpen_le_iSup_basicOpen_iff`: on an affine open, the basic
  open of `f` is covered by those of a set `s` iff `f` is in the radical of the ideal spanned by
  `s`; `AlgebraicGeometry.IsAffineOpen.mem_radical_span_setOf_basicOpen_mem_sieve` is the
  resulting statement for covering sieves of a basic open.
* `TauCeti.AlgebraicGeometry.overPullback_map_bijective_of_isIso_appTop`: over an affine base,
  base change along `j : T ⟶ S` is a bijection on morphisms `Y ⟶ Y'` into an affine `Y'` when
  `Γ(Y, 𝒪) → Γ(Y ×_S T, 𝒪)` is an isomorphism.
* `TauCeti.AlgebraicGeometry.Spec.exists_isIso_appTop_eq_comp_of_bijective`: when `S` is
  recovered from its sections over an open `W` of `Spec S`, the sections of a scheme identified
  with `W` over `Spec R` are `S`, compatibly with the maps from `R`.
* `TauCeti.AlgebraicGeometry.Spec.isLocalization_away_of_eq_basicOpen`: the functions on an open
  `D(t)` of `Spec A` form the localization `A_t`.
* `TauCeti.AlgebraicGeometry.Spec.isPullback_toSpecΓ_of_isPushout`: a scheme affine over a
  quasi-compact open `U` of `Spec R` whose ring of functions is `Γ(U, ⊤) ⊗[R] B` is the
  restriction of `Spec B` to `U`.
* `TauCeti.AlgebraicGeometry.Spec.isLocalization_away_of_opensRange_eq`: for a quasi-compact
  quasi-separated scheme `Y` over `Spec R`, the functions on the preimage of a basic open `D(r)` are
  `Γ(Y, ⊤)_r`.
* `TauCeti.AlgebraicGeometry.Spec.isLocalization_away_pullback_fst_ι_basicOpen`: for a
  quasi-compact quasi-separated scheme `V` over an open `U` of `Spec R`, the functions on the part
  of `V` over a basic open `D(r)` are `Γ(V, ⊤)_r`.
* `TauCeti.AlgebraicGeometry.Spec.isPullback_toSpecΓ_of_bijective_awayMap`: a scheme affine over a
  quasi-compact open `U` of `Spec R`, covered by basic opens `D(r)`, is the restriction of `Spec B`
  to `U` once its ring of functions agrees with `B` after inverting each `r`.
* `TauCeti.AlgebraicGeometry.Spec.bijective_awayMap_appTop_pullback_fst_ι`: for a quasi-compact
  quasi-separated scheme `Y` over `Spec R` and `D(r)` inside a quasi-compact open `U`, restriction
  of functions from `Y` to its part over `U` becomes bijective after inverting `r`.
* `AlgebraicGeometry.Scheme.Hom.bijective_awayMap_appTop_of_basicOpen_le`: for a quasi-compact
  open `W` of an affine scheme `U` and a basic open `D(b) ⊆ W`, restriction `Γ(U) → Γ(W)` becomes
  bijective after inverting `b`.
* `TauCeti.AlgebraicGeometry.commSq_SpecMap_ofHom`: a commutative square of commutative rings
  gives a commutative square of their spectra.
* `TauCeti.AlgebraicGeometry.exists_isAffine_isPullback_tensorProduct`: for morphisms
  `f : X ⟶ T` and `g : Y ⟶ T` of `S`-schemes with `X` and `Y` affine and `T ⟶ Spec Γ(T, 𝒪)` a
  monomorphism, for instance `T` quasi-affine, the fibre product of `f` and `g` is affine, with
  global sections isomorphic to `Γ(X, 𝒪) ⊗[Γ(T, 𝒪)] Γ(Y, 𝒪)`, and its projections induce the
  canonical ring maps `a ↦ a ⊗ₜ 1` and `b ↦ 1 ⊗ₜ b`.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The point of an affine open corresponding to a prime of its sections lies in that open. -/
@[simp]
theorem IsAffineOpen.fromSpec_mem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) : hU.fromSpec q ∈ U :=
  hU.range_fromSpec.le ⟨q, rfl⟩

/-- On an affine open `U`, the prime of `Γ(X, U)` of a point `fromSpec q` is `q`. -/
@[simp]
theorem IsAffineOpen.primeIdealOf_fromSpec {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (q : PrimeSpectrum Γ(X, U)) (hq : hU.fromSpec q ∈ U) :
    hU.primeIdealOf ⟨hU.fromSpec q, hq⟩ = q :=
  hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨_, hq⟩)

open IsLocalRing in
/-- Pulling the maximal ideal back to an affine open gives the prime ideal of the
image `l (closedPoint R)` of the closed point. -/
theorem IsAffineOpen.comap_maximalIdeal_germ_stalkClosedPointTo {Y : Scheme.{u}}
    {R : CommRingCat.{u}} [IsLocalRing R] (l : Spec R ⟶ Y)
    {U : Y.Opens} (hU : IsAffineOpen U) (hy : l (closedPoint R) ∈ U) :
    (maximalIdeal R).comap (Y.presheaf.germ U _ hy ≫ Scheme.stalkClosedPointTo l).hom =
      (hU.primeIdealOf ⟨_, hy⟩).asIdeal := by
  let := Y.presheaf.algebra_section_stalk ⟨_, hy⟩
  have := hU.isLocalization_stalk ⟨_, hy⟩
  rw [CommRingCat.hom_comp, ← Ideal.comap_comap, maximalIdeal_comap]
  exact IsLocalization.AtPrime.under_maximalIdeal (Y.presheaf.stalk (l (closedPoint R))) _

/-- On an affine open, a germ is a fraction with denominator outside the point's prime. -/
theorem IsAffineOpen.exists_mul_germ_eq_germ
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    {y : X} (hy : y ∈ U) (g : X.presheaf.stalk y) :
    ∃ x s : Γ(X, U), s ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal ∧
      IsUnit (X.presheaf.germ U y hy s) ∧
      g * X.presheaf.germ U y hy s = X.presheaf.germ U y hy x := by
  let _ := X.presheaf.algebra_section_stalk (U := U) ⟨y, hy⟩
  have := hU.isLocalization_stalk ⟨y, hy⟩
  obtain ⟨⟨x, ⟨s, hs⟩⟩, h⟩ := IsLocalization.surj (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl g
  refine ⟨x, s, hs, ?_, ?_⟩
  · simpa only [X.presheaf.stalk_open_algebraMap (U := U) ⟨y, hy⟩] using
      IsLocalization.map_units (X.presheaf.stalk y) ⟨s, hs⟩
  · simpa only [X.presheaf.stalk_open_algebraMap (U := U) ⟨y, hy⟩] using h

/-- A point closed in an affine open corresponds exactly to a maximal ideal of its sections. -/
theorem IsAffineOpen.isClosed_singleton_iff_primeIdealOf_isMaximal {X : Scheme.{u}}
    {U : X.Opens} (hU : IsAffineOpen U) (x : U) :
    IsClosed ({x} : Set U) ↔ (hU.primeIdealOf x).asIdeal.IsMaximal := by
  let e : U ≃ₜ PrimeSpectrum Γ(X, U) := hU.isoSpec.hom.homeomorph
  have he : e '' ({x} : Set U) = {hU.primeIdealOf x} := Set.image_singleton
  exact (e.isClosedEmbedding.isClosed_iff_image_isClosed.trans
    (Iff.of_eq (congrArg IsClosed he))).trans
      (hU.primeIdealOf x).isClosed_singleton_iff_isMaximal

/-- The global sections of the inverse of `X ≅ Spec Γ(X, ⊤)`, for an affine scheme `X`. -/
theorem Scheme.isoSpec_inv_appTop (X : Scheme.{u}) [IsAffine X] :
    X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
  have h : X.isoSpec.inv.appTop ≫ X.isoSpec.hom.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]
  rw [← Iso.comp_hom_eq_id]
  simpa [Scheme.isoSpec] using h

/-- The morphism `X ⟶ Spec Γ(X, ⊤)` induces an isomorphism on global sections. -/
instance Scheme.isIso_toSpecΓ_appTop (X : Scheme.{u}) : IsIso X.toSpecΓ.appTop := by
  rw [Scheme.toSpecΓ_appTop]
  infer_instance

/-- A morphism `f : X ⟶ Y` to an affine scheme factors as `X ⟶ Spec Γ(X, ⊤) ⟶ Spec Γ(Y, ⊤) ≅ Y`,
the middle map being induced by `f` on global sections. -/
@[reassoc (attr := simp)]
theorem Scheme.toSpecΓ_SpecMap_appTop_isoSpec_inv {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) :
    X.toSpecΓ ≫ Spec.map f.appTop ≫ Y.isoSpec.inv = f := by
  rw [← Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]

/-- A ring map `φ : R ⟶ Γ(Y, ⊤)` induces `g : Y ⟶ Spec R` exactly when it is the pullback of
global sections along `g`, identifying the global sections of `Spec R` with `R`. -/
theorem Scheme.toSpecΓ_SpecMap_eq_iff {Y : Scheme} {R : CommRingCat} {φ : R ⟶ Γ(Y, ⊤)}
    {g : Y ⟶ Spec R} :
    Y.toSpecΓ ≫ Spec.map φ = g ↔ φ = (Scheme.ΓSpecIso R).inv ≫ g.appTop := by
  constructor
  · rintro rfl
    rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  · rintro rfl
    rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]

/-- A morphism `f : X ⟶ Spec R` from an affine scheme is the spectrum of its map of global
sections, read through `X ≅ Spec Γ(X, ⊤)`, for the `R`-algebra structure of that map. -/
theorem Scheme.Hom.isoSpec_hom_comp_specAlgebraMap {R : Type u} [CommRing R] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of R)) [IsAffine X] [Algebra R Γ(X, ⊤)]
    (hf : algebraMap R Γ(X, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom) :
    X.isoSpec.hom ≫ Spec.algebraMap R Γ(X, ⊤) = f := by
  rw [Scheme.isoSpec_hom]
  exact Scheme.toSpecΓ_SpecMap_eq_iff.mpr (by rw [hf, CommRingCat.ofHom_hom])

/-- If `j : P ⟶ Q` induces a monomorphism on global sections, morphisms from `Q` to an affine
scheme are determined by their composites with `j`. -/
theorem Scheme.Hom.eq_of_comp_eq_of_mono_appTop {P Q Z : Scheme.{u}} [IsAffine Z] (j : P ⟶ Q)
    [Mono j.appTop] {a b : Q ⟶ Z} (h : j ≫ a = j ≫ b) : a = b :=
  ext_of_isAffine ((cancel_mono j.appTop).mp (by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, h]))

/-- Let `s : P ⟶ T` be a morphism of schemes which induces an isomorphism on global sections, for
instance the projection of the base change to `T` of a scheme with only constant functions. Two
morphisms from `P` to a scheme `Z` are equal if they agree at a section `x` of `s`, provided that
`Z ⟶ Spec Γ(Z, ⊤)` is a monomorphism, for instance if `Z` is affine or quasi-affine. -/
theorem Scheme.Hom.eq_of_section_comp_eq {P T Z : Scheme.{u}} [Mono Z.toSpecΓ] (s : P ⟶ T)
    [IsIso s.appTop] {x : T ⟶ P} (hx : x ≫ s = 𝟙 T) {a b : P ⟶ Z} (h : x ≫ a = x ≫ b) : a = b := by
  have : IsIso (s.appTop ≫ x.appTop) := by
    rw [← Scheme.Hom.comp_appTop, hx, Scheme.Hom.id_appTop]
    infer_instance
  have : IsIso x.appTop := .of_isIso_comp_left s.appTop _
  exact (cancel_mono Z.toSpecΓ).mp (x.eq_of_comp_eq_of_mono_appTop (by rw [reassoc_of% h]))

/-- If `j : P ⟶ Q` induces an isomorphism on global sections, precomposition with `j` is a
bijection from morphisms `Q ⟶ Z` to morphisms `P ⟶ Z`, for every affine scheme `Z`: every
morphism from `P` to an affine scheme extends uniquely along `j`. -/
noncomputable def Scheme.Hom.precompEquivOfIsIsoAppTop {P Q : Scheme.{u}} (j : P ⟶ Q)
    [IsIso j.appTop] (Z : Scheme.{u}) [IsAffine Z] : (Q ⟶ Z) ≃ (P ⟶ Z) := by
  have h (f : P ⟶ Z) :
      j ≫ (Q.toSpecΓ ≫ Spec.map (f.appTop ≫ inv j.appTop) ≫ Z.isoSpec.inv) = f := by
    rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp_assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Scheme.toSpecΓ_SpecMap_appTop_isoSpec_inv]
  exact
    { toFun := fun g ↦ j ≫ g
      invFun := fun f ↦ Q.toSpecΓ ≫ Spec.map (f.appTop ≫ inv j.appTop) ≫ Z.isoSpec.inv
      left_inv := fun g ↦ j.eq_of_comp_eq_of_mono_appTop (h (j ≫ g))
      right_inv := h }

@[simp]
theorem Scheme.Hom.precompEquivOfIsIsoAppTop_apply {P Q : Scheme.{u}} (j : P ⟶ Q)
    [IsIso j.appTop] (Z : Scheme.{u}) [IsAffine Z] (g : Q ⟶ Z) :
    j.precompEquivOfIsIsoAppTop Z g = j ≫ g :=
  (rfl)

/-- The extension of a morphism `f : P ⟶ Z` along `j` restricts to `f`. -/
@[reassoc (attr := simp)]
theorem Scheme.Hom.comp_precompEquivOfIsIsoAppTop_symm_apply {P Q : Scheme.{u}} (j : P ⟶ Q)
    [IsIso j.appTop] (Z : Scheme.{u}) [IsAffine Z] (f : P ⟶ Z) :
    j ≫ (j.precompEquivOfIsIsoAppTop Z).symm f = f :=
  (j.precompEquivOfIsIsoAppTop Z).apply_symm_apply f

/-- **Extension of morphisms to an open subscheme of an affine scheme.** If `j : P ⟶ Q` is
surjective and an isomorphism on global sections, and `Z` has an open immersion into an affine
scheme `A`, then every morphism `P ⟶ Z` extends uniquely along `j`. -/
theorem Scheme.Hom.existsUnique_comp_eq_of_isOpenImmersion {P Q Z A : Scheme.{u}} (j : P ⟶ Q)
    [Surjective j] [IsIso j.appTop] [IsAffine A] (i : Z ⟶ A) [IsOpenImmersion i] (f : P ⟶ Z) :
    ∃! g : Q ⟶ Z, j ≫ g = f := by
  -- The composite of `f` with the open immersion of `Z` in `A` extends.
  let g := (j.precompEquivOfIsIsoAppTop A).symm (f ≫ i)
  have hg : j ≫ g = f ≫ i := j.comp_precompEquivOfIsIsoAppTop_symm_apply _ _
  have hr : Set.range g ⊆ Set.range i := by
    rw [← range_eq_range_of_surjective _ g j hg]
    exact Scheme.Hom.range_comp_subset_range _ _
  refine ⟨IsOpenImmersion.lift i g hr, (cancel_mono i).mp ?_, fun g' (hg' : j ≫ g' = f) ↦
    IsOpenImmersion.lift_uniq i g hr g' (j.eq_of_comp_eq_of_mono_appTop ?_)⟩
  · rw [Category.assoc, IsOpenImmersion.lift_fac, hg]
  · rw [← Category.assoc, hg', hg]

/-- Morphisms into a quasi-affine scheme are determined by their effect on global sections. -/
theorem ext_of_isQuasiAffine {X Y : Scheme.{u}} [Y.IsQuasiAffine] {f g : X ⟶ Y}
    (e : f.appTop = g.appTop) : f = g := by
  rw [← cancel_mono Y.toSpecΓ, Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, e]

/-- The global sections of the fibre product `P` of two affine schemes `X` and `Y` over a scheme
`Z` are the tensor product of those of `X` and `Y` over those of `Z`, that is, they form a pushout
square of commutative rings, as soon as `Z ⟶ Spec Γ(Z, ⊤)` is a monomorphism, for instance when
`Z` is quasi-affine. For an affine base this is Mathlib's
`AlgebraicGeometry.isPushout_appTop_of_isPullback`. -/
theorem _root_.CategoryTheory.IsPullback.isPushout_appTop_of_mono_toSpecΓ {P X Y Z : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} [IsAffine X] [IsAffine Y] [Mono Z.toSpecΓ]
    (h : IsPullback fst snd f g) : IsPushout f.appTop g.appTop fst.appTop snd.appTop := by
  -- `P` is also the fibre product over `Spec Γ(Z, ⊤)`, which has the global sections of `Z`.
  exact (isPushout_appTop_of_isPullback (h.comp_mono Z.toSpecΓ)).of_iso (asIso Z.toSpecΓ.appTop)
    (.refl _) (.refl _) (.refl _) (Category.comp_id _) (Category.comp_id _) (by simp) (by simp)

/-- Let `f : V ⟶ U` be an affine morphism to a quasi-affine scheme and `s : S ⟶ U` a morphism.
Every ring map `ψ : Γ(V, ⊤) ⟶ Γ(S, ⊤)` compatible with the maps from `Γ(U, ⊤)` is induced by a
morphism `S ⟶ V` over `U`, which is unique by `AlgebraicGeometry.ext_of_isQuasiAffine`. -/
theorem Scheme.Hom.exists_comp_eq_and_appTop_eq {V U S : Scheme.{u}} (f : V ⟶ U) [IsAffineHom f]
    [U.IsQuasiAffine] (s : S ⟶ U) (ψ : Γ(V, ⊤) ⟶ Γ(S, ⊤)) (hψ : f.appTop ≫ ψ = s.appTop) :
    ∃ g : S ⟶ V, g ≫ f = s ∧ g.appTop = ψ := by
  have hpb := isPullback_toSpecΓ_toSpecΓ f
  have hw : s ≫ U.toSpecΓ = (S.toSpecΓ ≫ Spec.map ψ) ≫ Spec.map f.appTop := by
    rw [Category.assoc, ← Spec.map_comp, hψ, Scheme.toSpecΓ_naturality]
  obtain ⟨g, hgf, hg⟩ : ∃ g : S ⟶ V, g ≫ f = s ∧ g ≫ V.toSpecΓ = S.toSpecΓ ≫ Spec.map ψ :=
    ⟨hpb.lift s _ hw, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _⟩
  refine ⟨g, hgf, ?_⟩
  -- Compare the maps on global sections of the two sides of `hg`.
  have h := congr(Scheme.Hom.appTop $hg)
  simp only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, Scheme.ΓSpecIso_naturality] at h
  exact (cancel_epi _).mp h

/-- On an affine scheme `Z`, the stalk at `(isAffineOpen_top Z).fromSpec y` is a `Γ(Z, ⊤)`-algebra
via the germ map on `⊤`. -/
noncomputable instance Scheme.algebraStalkFromSpecTop (Z : Scheme.{u}) [IsAffine Z]
    (y : PrimeSpectrum Γ(Z, ⊤)) :
    Algebra Γ(Z, ⊤) (Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec y)) :=
  TopCat.Presheaf.algebra_section_stalk Z.presheaf ⟨(isAffineOpen_top Z).fromSpec y, trivial⟩

/-- The `Γ(Z, ⊤)`-algebra map to the stalk at `(isAffineOpen_top Z).fromSpec y` is `germ` on `⊤`. -/
@[simp] theorem Scheme.algebraMap_stalk_fromSpecTop (Z : Scheme.{u}) [IsAffine Z]
    (y : PrimeSpectrum Γ(Z, ⊤)) :
    algebraMap Γ(Z, ⊤) (Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec y)) =
      (Z.presheaf.germ ⊤ ((isAffineOpen_top Z).fromSpec y) trivial).hom := rfl

/-- On an affine scheme `Z`, the stalk at the point of a prime `M` of `Γ(Z, ⊤)` is `AtPrime M`. -/
instance Scheme.isLocalization_stalk_fromSpecTop (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] :
    IsLocalization.AtPrime (Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩)) M :=
  (isAffineOpen_top Z).isLocalization_stalk' ⟨M, hM⟩ trivial

/-- On an affine scheme `Z`, the canonical `Γ(Z, ⊤)`-algebra isomorphism between
`Localization.AtPrime M` and the stalk at the point corresponding to a prime `M` of `Γ(Z, ⊤)`. -/
noncomputable def Scheme.stalkFromSpecTopAlgEquiv (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] :
    Localization.AtPrime M ≃ₐ[Γ(Z, ⊤)] Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩) :=
  IsLocalization.algEquiv M.primeCompl _ _

/-- Evaluating `Z.stalkFromSpecTopAlgEquiv M` on `algebraMap _ _ r` recovers the germ of `r`. -/
theorem Scheme.stalkFromSpecTopAlgEquiv_algebraMap (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] (r : Γ(Z, ⊤)) :
    Z.stalkFromSpecTopAlgEquiv M (algebraMap Γ(Z, ⊤) (Localization.AtPrime M) r) =
      Z.presheaf.germ ⊤ ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩) trivial r :=
  (Z.stalkFromSpecTopAlgEquiv M).commutes r

/-- Evaluating `Z.stalkFromSpecTopAlgEquiv M` on `mk' r s` produces `mk' r s` in the stalk. -/
@[simp] theorem Scheme.stalkFromSpecTopAlgEquiv_mk' (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] (r : Γ(Z, ⊤)) (s : M.primeCompl) :
    Z.stalkFromSpecTopAlgEquiv M (IsLocalization.mk' (Localization.AtPrime M) r s) =
      IsLocalization.mk' (Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩)) r s :=
  IsLocalization.algEquiv_mk' r s

/-- Evaluating `(Z.stalkFromSpecTopAlgEquiv M).symm` on `mk' r s` in the stalk gives `mk' r s`. -/
@[simp] theorem Scheme.stalkFromSpecTopAlgEquiv_symm_mk' (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] (r : Γ(Z, ⊤)) (s : M.primeCompl) :
    (Z.stalkFromSpecTopAlgEquiv M).symm
      (IsLocalization.mk' (Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩)) r s) =
      IsLocalization.mk' (Localization.AtPrime M) r s :=
  IsLocalization.algEquiv_symm_mk' r s

/-- Evaluating `(Z.stalkFromSpecTopAlgEquiv M).symm` on `germ r` gives `algebraMap _ _ r`. -/
@[simp] theorem Scheme.stalkFromSpecTopAlgEquiv_symm_germ (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] (r : Γ(Z, ⊤)) :
    (Z.stalkFromSpecTopAlgEquiv M).symm
      (Z.presheaf.germ ⊤ ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩) trivial r) =
      algebraMap Γ(Z, ⊤) (Localization.AtPrime M) r :=
  (Z.stalkFromSpecTopAlgEquiv M).symm.commutes r

/-- Extending an ideal of `Γ(Z, ⊤)` via `germ` and `(Z.stalkFromSpecTopAlgEquiv M).symm` gives its
extension to `Localization.AtPrime M`. -/
@[simp] theorem Scheme.map_germ_stalkFromSpecTopAlgEquiv_symm (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] (𝔞 : Ideal Γ(Z, ⊤)) :
    (𝔞.map (Z.presheaf.germ ⊤ ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩) trivial).hom).map
      (Z.stalkFromSpecTopAlgEquiv M).symm = 𝔞.map (algebraMap Γ(Z, ⊤) (Localization.AtPrime M)) :=
  Ideal.map_map_algebraMap (Z.stalkFromSpecTopAlgEquiv M).symm 𝔞

/-- Transporting a stalkwise principal-and-annihilator equation on an affine scheme `Z` at `M` to
`Localization.AtPrime M`. -/
theorem Scheme.exists_map_atPrime_eq_span_singleton_and_annihilator (Z : Scheme.{u}) [IsAffine Z]
    (M : Ideal Γ(Z, ⊤)) [hM : M.IsPrime] {𝔞 𝔟 : Ideal Γ(Z, ⊤)}
    {a : Z.presheaf.stalk ((isAffineOpen_top Z).fromSpec ⟨M, hM⟩)}
    (h𝔞 : 𝔞.map (Z.presheaf.germ ⊤ _ trivial).hom = Ideal.span {a})
    (h𝔟 : 𝔟.map (Z.presheaf.germ ⊤ _ trivial).hom = (Ideal.span {a}).annihilator) :
    ∃ x : Localization.AtPrime M,
      𝔞.map (algebraMap Γ(Z, ⊤) (Localization.AtPrime M)) = Ideal.span {x} ∧
        𝔟.map (algebraMap Γ(Z, ⊤) (Localization.AtPrime M)) = (Ideal.span {x}).annihilator :=
  ⟨(Z.stalkFromSpecTopAlgEquiv M).symm a,
    (Z.stalkFromSpecTopAlgEquiv M).map_eq_span_singleton_and_annihilator h𝔞 h𝔟⟩

/-- Restricting a morphism over an affine open and composing with its map from the
spectrum recovers the original morphism on the preimage. -/
theorem Scheme.Hom.morphismRestrict_isoSpec_hom_fromSpec {X Y : Scheme.{u}}
    (f : X ⟶ Y) {U : Y.Opens} (hU : IsAffineOpen U) :
    ((f ∣_ U) ≫ hU.isoSpec.hom) ≫ hU.fromSpec = (f ⁻¹ᵁ U).ι ≫ f := by
  rw [Category.assoc, hU.isoSpec_hom_fromSpec, morphismRestrict_ι]

/-- On an affine open `U` of `X`, the morphism `f : X ⟶ Spec R` restricted along
`Spec Γ(X, U) ⟶ X` is the spectrum of the ring map `R → Γ(X, U)` induced by `f`. -/
theorem IsAffineOpen.fromSpec_comp_eq_SpecMap {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : X ⟶ Spec R) {U : X.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ f = Spec.map ((Scheme.ΓSpecIso R).inv ≫ f.appLE ⊤ U le_top) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]

/-- The structure map `R → Γ(Spec R, ⊤)` is the inverse of `Γ(Spec R, ⊤) ≅ R`. This is Mathlib's
`Scheme.ΓSpecIso_inv`, whose right-hand side uses the algebra structure of the structure sheaf
rather than the one of `Γ(Spec R, ⊤)`, so it does not rewrite the statements below. -/
private theorem algebraMap_Spec_top {R : CommRingCat.{u}} :
    algebraMap R Γ(Spec R, ⊤) = (Scheme.ΓSpecIso R).inv.hom := by
  simp only [IsAffineOpen.algebraMap_Spec_obj, homOfLE_refl, op_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- The structure map `R → Γ(Spec R, ⊤)` is bijective. -/
theorem bijective_algebraMap_Spec_top {R : CommRingCat.{u}} :
    Function.Bijective (algebraMap R Γ(Spec R, ⊤)) := by
  rw [algebraMap_Spec_top]
  exact ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv

/-- `Spec Γ(Spec R, ⊤) ⟶ Spec R` induced by `R → Γ(Spec R, ⊤)` is the inclusion of the affine open
`⊤`. -/
theorem Spec_map_algebraMap_Spec_top {R : CommRingCat.{u}} :
    Spec.map (CommRingCat.ofHom (algebraMap R Γ(Spec R, ⊤))) =
      (isAffineOpen_top (Spec R)).fromSpec := by
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, algebraMap_Spec_top,
    CommRingCat.ofHom_hom]

/-- Pointwise form of `AlgebraicGeometry.IsAffineOpen.map_fromSpec`: for affine opens `V ≤ U`,
the point of `Spec Γ(X, U)` induced by restriction from a point `p` of `Spec Γ(X, V)` is the
same point of `X` as `p`. -/
theorem IsAffineOpen.map_fromSpec_apply {X : Scheme.{u}} {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (f : Opposite.op U ⟶ Opposite.op V) (p : Spec Γ(X, V)) :
    hU.fromSpec (Spec.map (X.presheaf.map f) p) = hV.fromSpec p := by
  rw [← Scheme.Hom.comp_apply, IsAffineOpen.map_fromSpec]

/-- For affine opens `V ≤ U`, restriction of sections induces an open immersion
`Spec Γ(X, V) ⟶ Spec Γ(X, U)`. -/
theorem IsAffineOpen.isOpenImmersion_SpecMap_presheaf_map {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (f : Opposite.op U ⟶ Opposite.op V) :
    IsOpenImmersion (Spec.map (X.presheaf.map f)) := by
  have : IsOpenImmersion (Spec.map (X.presheaf.map f) ≫ hU.fromSpec) := by
    rw [IsAffineOpen.map_fromSpec _ hV]
    infer_instance
  exact IsOpenImmersion.of_comp _ hU.fromSpec

/-- On affine opens `V ≤ U` of a scheme, the isomorphisms `U ≅ Spec Γ(X, U)` and
`V ≅ Spec Γ(X, V)` carry the restriction `Spec Γ(X, V) ⟶ Spec Γ(X, U)` to the inclusion `V ⟶ U`. -/
theorem IsAffineOpen.SpecMap_presheaf_map_comp_isoSpec_inv {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    Spec.map (X.presheaf.map (homOfLE h).op) ≫ hU.isoSpec.inv = hV.isoSpec.inv ≫ X.homOfLE h := by
  rw [← cancel_mono U.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
    IsAffineOpen.isoSpec_inv_ι, IsAffineOpen.isoSpec_inv_ι]
  exact IsAffineOpen.map_fromSpec hU hV (homOfLE h).op

/-- On affine opens `V ≤ U` of a scheme, the square relating the restriction
`Spec Γ(X, V) ⟶ Spec Γ(X, U)` to the inclusion `V ⟶ U` through `U ≅ Spec Γ(X, U)` and
`V ≅ Spec Γ(X, V)` is a pullback square, as its vertical sides are isomorphisms. -/
theorem IsAffineOpen.isPullback_SpecMap_presheaf_map_isoSpec_inv {X : Scheme.{u}}
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    CategoryTheory.IsPullback (Spec.map (X.presheaf.map (homOfLE h).op)) hV.isoSpec.inv
      hU.isoSpec.inv (X.homOfLE h) :=
  CategoryTheory.IsPullback.of_vert_isIso ⟨hU.SpecMap_presheaf_map_comp_isoSpec_inv hV h⟩

/-- A morphism `f : Spec R ⟶ X` whose image lies in an affine open `U` of `X` is the spectrum of a
ring map `Γ(X, U) ⟶ R` followed by `Spec Γ(X, U) ⟶ X`. -/
theorem IsAffineOpen.exists_SpecMap_comp_fromSpec_eq {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : Spec R ⟶ X) {U : X.Opens} (hU : IsAffineOpen U) (hf : Set.range f ⊆ U) :
    ∃ φ : Γ(X, U) ⟶ R, Spec.map φ ≫ hU.fromSpec = f := by
  have hle : (⊤ : (Spec R).Opens) ≤ f ⁻¹ᵁ U := fun x _ ↦ hf ⟨x, rfl⟩
  refine ⟨f.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso R).hom, ?_⟩
  rw [Spec.map_comp_assoc, IsAffineOpen.SpecMap_appLE_fromSpec f hU (isAffineOpen_top _) hle,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

/-- A morphism `l : Spec R ⟶ X` whose composition with a morphism `q : Z ⟶ Spec R`, surjective on
points, factors through `Spec Γ(X, U)` for an affine open `U` of `X`, is itself the spectrum of a
ring map `Γ(X, U) ⟶ R` followed by `Spec Γ(X, U) ⟶ X`. -/
theorem IsAffineOpen.exists_SpecMap_comp_fromSpec_eq_of_comp_eq {X Z : Scheme.{u}}
    {R : CommRingCat.{u}} {U : X.Opens} (hU : IsAffineOpen U) {q : Z ⟶ Spec R}
    (hq : Function.Surjective q) {l : Spec R ⟶ X} {a : Z ⟶ Spec Γ(X, U)}
    (h : q ≫ l = a ≫ hU.fromSpec) :
    ∃ φ : Γ(X, U) ⟶ R, Spec.map φ ≫ hU.fromSpec = l := by
  refine IsAffineOpen.exists_SpecMap_comp_fromSpec_eq l hU ?_
  have h' : l ∘ q = hU.fromSpec ∘ a := congrArg (fun m : Z ⟶ X ↦ ⇑m) h
  rw [← hU.range_fromSpec, ← hq.range_comp l, h']
  exact Set.range_comp_subset_range _ _

/-- The coordinate ring isomorphism induced by an open immersion from `Spec R` to `X`,
from the sections over its image to `R`. -/
noncomputable def Scheme.Hom.specChartRingHom {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : Spec R ⟶ X) [IsOpenImmersion f] : Γ(X, f.opensRange) ⟶ R :=
  Spec.preimage (f.isoOpensRange ≪≫ (isAffineOpen_opensRange f).isoSpec).hom

/-- In the coordinates of its image, an affine open immersion is the spectrum of
`specChartRingHom` followed by the canonical inclusion. -/
theorem Scheme.Hom.specChartRingHom_fromSpec {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : Spec R ⟶ X) [IsOpenImmersion f] :
    Spec.map f.specChartRingHom ≫ (isAffineOpen_opensRange f).fromSpec = f := by
  rw [specChartRingHom, Spec.map_preimage, Iso.trans_hom,
    Category.assoc, IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc, Scheme.Hom.isoOpensRange_hom_ι]

/-- An affine open immersion identifies its coordinate ring with the sections over its image. -/
instance Scheme.Hom.isIso_specChartRingHom {X : Scheme.{u}} {R : CommRingCat.{u}}
    (f : Spec R ⟶ X) [IsOpenImmersion f] : IsIso f.specChartRingHom := by
  have : IsIso (Scheme.Spec.map f.specChartRingHom.op) := by
    rw [Scheme.Spec_map, Quiver.Hom.unop_op, specChartRingHom, Spec.map_preimage]
    infer_instance
  have : IsIso f.specChartRingHom.op := isIso_of_reflects_iso _ Scheme.Spec
  exact isIso_of_op _

/-- If `f : Y ⟶ X` maps all of `Y` into an affine open `U`, then `f` is recovered from its ring
map `Γ(X, U) ⟶ Γ(Y, ⊤)` via `Y ⟶ Spec Γ(Y, ⊤) ⟶ Spec Γ(X, U) ≅ U ⟶ X`. -/
theorem Scheme.Hom.toSpecΓ_SpecMap_appLE_fromSpec {X Y : Scheme.{u}} (f : Y ⟶ X) {U : X.Opens}
    (hU : IsAffineOpen U) (e : ⊤ ≤ f ⁻¹ᵁ U) :
    Y.toSpecΓ ≫ Spec.map (f.appLE U ⊤ e) ≫ hU.fromSpec = f := by
  -- Precompose with `⊤ ≅ Y`, where `toSpecΓ` becomes `Scheme.Opens.toSpecΓ` of the open `⊤`;
  -- then `toSpecΓ ≫ Spec.map (appLE)` is `resLE ≫ toSpecΓ` and `toSpecΓ ≫ fromSpec` is `ι`.
  rw [← cancel_epi Y.topIso.hom, Scheme.topIso_hom, ← Category.assoc, ← Scheme.Opens.toSpecΓ_top,
    Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, IsAffineOpen.toSpecΓ_fromSpec,
    Scheme.Hom.resLE_comp_ι]

/-- For an open `U` of `X`, the map `Γ(X, U) ≅ Γ(Spec Γ(X, U), ⊤) ⟶ Γ(U, T)` induced on the
sections over an open `T` of `U` by the canonical morphism `U ⟶ Spec Γ(X, U)` is restriction of
functions from `U` to `T`. -/
theorem Scheme.Opens.ΓSpecIso_inv_comp_toSpecΓ_appLE {X : Scheme.{u}} (U : X.Opens)
    (T : U.toScheme.Opens) :
    (Scheme.ΓSpecIso Γ(X, U)).inv ≫ U.toSpecΓ.appLE ⊤ T le_top = U.ι.appLE U T (by simp) := by
  rw [← Scheme.Hom.appLE_map U.toSpecΓ le_top (homOfLE (le_top : T ≤ ⊤)).op,
    ← Scheme.Hom.appLE_map U.ι (by simp) (homOfLE (le_top : T ≤ ⊤)).op, ← Category.assoc]
  congr 1
  have h₁ : U.toSpecΓ.appLE ⊤ ⊤ le_top = U.toSpecΓ.appTop := Scheme.Hom.appLE_eq_app _
  have h₂ : U.ι.appLE U ⊤ (by simp) = U.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    -- Both sides restrict along the equality `U.ι ''ᵁ ⊤ = U`; morphisms of opens are unique.
    rfl
  rw [h₁, h₂, Scheme.Opens.toSpecΓ_appTop, Iso.inv_hom_id_assoc]

/-- The map `Γ(B, V) ⟶ Γ(U, T)` induced by the structure morphism `U ⟶ Spec Γ(B, V)` of an open
subscheme `U` of `Z` over the affine open `V` of `B` is `k.appLE` followed by restriction to `T`. -/
lemma Scheme.Hom.ΓSpecIso_inv_comp_resLE_isoSpec_appLE {Z B : Scheme.{u}} (k : Z ⟶ B) {V : B.Opens}
    (hV : IsAffineOpen V) (U : Z.Opens) (e : U ≤ k ⁻¹ᵁ V) (T : U.toScheme.Opens) :
    (Scheme.ΓSpecIso Γ(B, V)).inv ≫ (k.resLE V U e ≫ hV.isoSpec.hom).appLE ⊤ T le_top =
      k.appLE V U e ≫ U.ι.appLE U T (by simp) := by
  calc (Scheme.ΓSpecIso Γ(B, V)).inv ≫ (k.resLE V U e ≫ hV.isoSpec.hom).appLE ⊤ T le_top
      _ = (Scheme.ΓSpecIso Γ(B, V)).inv ≫
          (U.toSpecΓ ≫ Spec.map (k.appLE V U e)).appLE ⊤ T (by simp) := by
        simp only [IsAffineOpen.isoSpec_hom, ← Scheme.Opens.toSpecΓ_SpecMap_appLE]
      _ = (Scheme.ΓSpecIso Γ(B, V)).inv ≫ (Spec.map (k.appLE V U e)).appTop ≫
          U.toSpecΓ.appLE ⊤ T (by simp) :=
        congrArg _ (Scheme.Hom.comp_appLE _ _ _ _ _)
      _ = k.appLE V U e ≫ U.ι.appLE U T (by simp) := by
        rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
          Scheme.Opens.ΓSpecIso_inv_comp_toSpecΓ_appLE]

/-- For a commutative square `g' ≫ f = f' ≫ g`, an open `U` of `Y` and an open `V ≤ g⁻¹ U` of
`Y'`, the restriction `f'⁻¹ V ⟶ f⁻¹ U` of `g'` lies over `Spec Γ(Y', V) ⟶ Spec Γ(Y, U)`, through
the restrictions of `f'` and `f` followed by the canonical maps `V ⟶ Spec Γ(Y', V)` and
`U ⟶ Spec Γ(Y, U)`. -/
lemma _root_.CategoryTheory.CommSq.commSq_resLE_preimage
    {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (H : CommSq g' f' f g) {U : Y.Opens} {V : Y'.Opens} (hVU : V ≤ g ⁻¹ᵁ U) :
    CommSq (g'.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ V) (H.preimage_le_preimage_of_le hVU))
      ((f' ∣_ V) ≫ V.toSpecΓ) ((f ∣_ U) ≫ U.toSpecΓ) (Spec.map (g.appLE U V hVU)) :=
  ⟨by simp [← Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.resLE_comp_resLE_assoc, H.w]⟩

/-- For a cartesian square `g' ≫ f = f' ≫ g`, an affine open `U` of `Y` and an affine open
`V ≤ g⁻¹ U` of `Y'`, the open subscheme `f'⁻¹ V` of `X'` is the base change of the open subscheme
`f⁻¹ U` of `X` along `Spec Γ(Y', V) ⟶ Spec Γ(Y, U)`. -/
lemma _root_.CategoryTheory.IsPullback.isPullback_resLE_preimage
    {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}
    (H : IsPullback g' f' f g) {U : Y.Opens} (hU : IsAffineOpen U) {V : Y'.Opens}
    (hV : IsAffineOpen V) (hVU : V ≤ g ⁻¹ᵁ U) :
    letI := f.preimageOverAffineOpen hU
    letI := f'.preimageOverAffineOpen hV
    IsPullback (g'.resLE (f ⁻¹ᵁ U) (f' ⁻¹ᵁ V) (H.toCommSq.preimage_le_preimage_of_le hVU))
      ((f' ⁻¹ᵁ V).toScheme ↘ Spec (.of Γ(Y', V)))
      ((f ⁻¹ᵁ U).toScheme ↘ Spec (.of Γ(Y, U))) (Spec.map (g.appLE U V hVU)) := by
  rw [f.preimageOverAffineOpen_over_eq_resLE_comp_isoSpec_hom hU,
    f'.preimageOverAffineOpen_over_eq_resLE_comp_isoSpec_hom hV]
  have hle := H.toCommSq.preimage_le_preimage_of_le hVU
  exact (Scheme.Hom.isPullback_resLE H hVU le_rfl (inf_eq_right.2 hle).symm).paste_vert
    (IsPullback.of_vert_isIso ⟨(Scheme.Opens.toSpecΓ_SpecMap_appLE g U V hVU).symm⟩)

/-- Reading a function on an affine open chart `ι : Spec A ⟶ X` as an element of `A` and
mapping it along `φ : A ⟶ A'` is the same as restricting it to the image `V` of `Spec A'` and
reading it as an element of `A'`. -/
theorem Scheme.ΓSpecIso_appIso_hom_map_eq_restrict {X : Scheme.{u}} {A A' : CommRingCat.{u}}
    (φ : A ⟶ A') (ι : Spec A ⟶ X) (j : Spec A' ⟶ X) [IsOpenImmersion ι]
    [IsOpenImmersion j] (h : Spec.map φ ≫ ι = j) {V : X.Opens}
    (hle : V ≤ ι ''ᵁ ⊤) (hV : j ''ᵁ ⊤ = V) (a : Γ(X, ι ''ᵁ ⊤)) :
    φ ((Scheme.ΓSpecIso A).hom ((ι.appIso ⊤).hom a)) =
      (Scheme.ΓSpecIso A').hom ((j.appIso ⊤).hom
        (X.presheaf.map (eqToHom hV).op (X.presheaf.map (homOfLE hle).op a))) := by
  subst hV
  have h' := Scheme.Hom.ΓSpecIso_appIso_hom_appLE_of_comp_eq (𝟙 X) j ι φ
    (by simpa using h.symm) hle a
  rw [Scheme.Hom.id_appLE] at h'
  simpa only [eqToHom_refl, op_id, X.presheaf.map_id, CommRingCat.id_apply] using h'.symm

/-- On an affine open chart `ι : Spec A ⟶ X` lying over `Spec R` through `φ : R ⟶ A`, a function on
`Spec R` pulled back along `f : X ⟶ Spec R` and read as an element of `A` is its image under
`φ`. -/
theorem Scheme.ΓSpecIso_appIso_hom_appLE {X : Scheme.{u}} {R A : CommRingCat.{u}}
    (ι : Spec A ⟶ X) [IsOpenImmersion ι] (f : X ⟶ Spec R) (φ : R ⟶ A) (h : ι ≫ f = Spec.map φ)
    (a : Γ(Spec R, ⊤)) :
    (Scheme.ΓSpecIso A).hom ((ι.appIso ⊤).hom (f.appLE ⊤ (ι ''ᵁ ⊤) le_top a)) =
      φ ((Scheme.ΓSpecIso R).hom a) := by
  have hnat := Scheme.Hom.appLE_ΓSpecIso_hom_naturality (𝟙 (Spec R)) φ
    (by simpa using h) (V := ⊤) le_top le_top
  simp only [Scheme.Hom.id_appLE (Spec R) (le_refl ⊤), homOfLE_refl, op_id,
    (Spec R).presheaf.map_id, Category.id_comp] at hnat
  suffices h' : f.appLE ⊤ (ι ''ᵁ ⊤) le_top ≫ (ι.appIso ⊤).hom ≫ (Scheme.ΓSpecIso A).hom =
      (Scheme.ΓSpecIso R).hom ≫ φ from congr($h' a)
  rw [← cancel_epi (Scheme.ΓSpecIso R).inv, Iso.inv_hom_id_assoc, Scheme.Hom.appIso_hom',
    reassoc_of% Scheme.Hom.appLE_comp_appLE ι f ⊤ (ι ''ᵁ ⊤) ⊤ le_top
    (Scheme.Hom.preimage_image_eq _ _).ge]
  rw [hnat, Iso.inv_hom_id_assoc]

/-- The opens underlying affine opens form a basis for the topology of a scheme. -/
theorem Scheme.isBasis_range_affineOpens (X : Scheme.{u}) :
    TopologicalSpace.Opens.IsBasis (Set.range (fun U : X.affineOpens ↦ U.val)) := by
  rw [Subtype.range_val]
  exact X.isBasis_affineOpens

/-- For a morphism `g : S' ⟶ S`, the affine opens of `S'` contained in the preimage of an affine
open of `S` form a basis of the topology of `S'`. -/
theorem Scheme.Hom.isBasis_range_affineOpens_le_preimage {S S' : Scheme.{u}} (g : S' ⟶ S) :
    TopologicalSpace.Opens.IsBasis (Set.range fun i :
      {p : S'.affineOpens × S.affineOpens // (p.1 : S'.Opens) ≤ g ⁻¹ᵁ p.2} ↦
        (i.val.1 : S'.Opens)) := by
  refine TopologicalSpace.Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ?_
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g x)) isOpen_univ
  obtain ⟨_, ⟨U', hU', rfl⟩, hxU', hU'U⟩ :=
    S'.isBasis_affineOpens.exists_subset_of_mem_open (⟨hx, hxV⟩ : x ∈ U ⊓ g ⁻¹ᵁ V)
      (U ⊓ g ⁻¹ᵁ V).isOpen
  exact ⟨U', ⟨⟨(⟨U', hU'⟩, ⟨V, hV⟩), fun y hy ↦ (hU'U hy).2⟩, rfl⟩, hxU', fun y hy ↦ (hU'U hy).1⟩

/-- For morphisms `h : S'' ⟶ S'` and `g : S' ⟶ S`, the affine opens `V'` of `S''` with
`V' ≤ h⁻¹ V` for an affine open `V` of `S'` with `V ≤ g⁻¹ W` for an affine open `W` of `S` form a
basis of the topology of `S''`. -/
theorem Scheme.Hom.isBasis_range_affineOpens_le_preimage_le_preimage {S S' S'' : Scheme.{u}}
    (h : S'' ⟶ S') (g : S' ⟶ S) :
    TopologicalSpace.Opens.IsBasis (Set.range fun i :
      {p : S''.affineOpens × S'.affineOpens × S.affineOpens //
        (p.1 : S''.Opens) ≤ h ⁻¹ᵁ p.2.1 ∧ (p.2.1 : S'.Opens) ≤ g ⁻¹ᵁ p.2.2} ↦
        (i.val.1 : S''.Opens)) := by
  refine TopologicalSpace.Opens.isBasis_iff_nbhd.mpr fun {U x} hx ↦ ?_
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g (h x))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVW⟩ :=
    S'.isBasis_affineOpens.exists_subset_of_mem_open hxW (g ⁻¹ᵁ W).isOpen
  obtain ⟨_, ⟨V', hV', rfl⟩, hxV', hV'U⟩ :=
    S''.isBasis_affineOpens.exists_subset_of_mem_open (⟨hx, hxV⟩ : x ∈ U ⊓ h ⁻¹ᵁ V)
      (U ⊓ h ⁻¹ᵁ V).isOpen
  exact ⟨V', ⟨⟨(⟨V', hV'⟩, ⟨V, hV⟩, ⟨W, hW⟩), fun y hy ↦ (hV'U hy).2, hVW⟩, rfl⟩, hxV',
    fun y hy ↦ (hV'U hy).1⟩

/-- For a commutative square `t ≫ r = l ≫ b` of schemes, the affine opens `O` of `X` with
`O ≤ t⁻¹ V` and `O ≤ l⁻¹ V'` for affine opens `V` of `Y` and `V'` of `W` lying over a common
affine open `U` of `Z` form a basis of the topology of `X`. -/
theorem _root_.CategoryTheory.CommSq.isBasis_range_affineOpens_le_preimage {X Y W Z : Scheme.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} (sq : CommSq t l r b) :
    TopologicalSpace.Opens.IsBasis (Set.range fun i :
      {p : X.affineOpens × Y.affineOpens × W.affineOpens × Z.affineOpens //
        (p.1 : X.Opens) ≤ t ⁻¹ᵁ p.2.1 ∧ (p.1 : X.Opens) ≤ l ⁻¹ᵁ p.2.2.1 ∧
          (p.2.1 : Y.Opens) ≤ r ⁻¹ᵁ p.2.2.2 ∧ (p.2.2.1 : W.Opens) ≤ b ⁻¹ᵁ p.2.2.2} ↦
        (i.val.1 : X.Opens)) := by
  refine TopologicalSpace.Opens.isBasis_iff_nbhd.mpr fun {O x} hx ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (r (t x))) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hxU (r ⁻¹ᵁ U).isOpen
  have hxU' : b (l x) ∈ U := by rwa [← Scheme.Hom.comp_apply, ← sq.w]
  obtain ⟨_, ⟨V', hV', rfl⟩, hxV', hV'U⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open hxU' (b ⁻¹ᵁ U).isOpen
  obtain ⟨_, ⟨O', hO', rfl⟩, hxO', hO'O⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (⟨⟨hx, hxV⟩, hxV'⟩ : x ∈ O ⊓ t ⁻¹ᵁ V ⊓ l ⁻¹ᵁ V') (O ⊓ t ⁻¹ᵁ V ⊓ l ⁻¹ᵁ V').isOpen
  exact ⟨O', ⟨⟨(⟨O', hO'⟩, ⟨V, hV⟩, ⟨V', hV'⟩, ⟨U, hU⟩), fun y hy ↦ (hO'O hy).1.2,
    fun y hy ↦ (hO'O hy).2, hVU, hV'U⟩, rfl⟩, hxO', fun y hy ↦ (hO'O hy).1.1⟩

/-- If a scheme morphism induces the topology on its source, the preimages of affine opens in
the target form a basis for the source. -/
theorem Scheme.Hom.isBasis_range_preimage_affineOpens_of_isInducing
    {X Z : Scheme.{u}} (i : Z ⟶ X) (hi : Topology.IsInducing i) :
    TopologicalSpace.Opens.IsBasis (Set.range fun V : X.affineOpens ↦ i ⁻¹ᵁ V.val) := by
  rw [← Set.image_eq_range]
  exact X.isBasis_affineOpens.of_isInducing hi

/-- **Fixed points of an endomorphism of an affine scheme.** For an endomorphism `f` of an affine
scheme `X`, the elements `f^*(a) - a` of `Γ(X, ⊤)` generate the unit ideal if and only if `f` fixes
no point of `X` with values in a nonempty scheme: a point `x : T ⟶ X` with `x ≫ f = x` forces `T`
to be empty. The ideal generated by these elements cuts out the scheme-theoretic fixed locus
of `f`. -/
theorem Scheme.Hom.span_range_appTop_sub_eq_top_iff {X : Scheme.{u}} [IsAffine X] (f : X ⟶ X) :
    Ideal.span (Set.range fun a : Γ(X, ⊤) ↦ f.appTop a - a) = ⊤ ↔
      ∀ (T : Scheme.{u}) (x : T ⟶ X), x ≫ f = x → IsEmpty T := by
  constructor
  · -- the global sections of a fixed point kill every `f^*(a) - a`, hence the unit ideal
    intro h T x hx
    by_contra hT
    have : Nonempty (⊤ : T.Opens) := ⟨⟨(not_isEmpty_iff.1 hT).some, trivial⟩⟩
    have hle : Ideal.span (Set.range fun a : Γ(X, ⊤) ↦ f.appTop a - a) ≤
        RingHom.ker x.appTop.hom := by
      rw [Ideal.span_le]
      rintro _ ⟨a, rfl⟩
      have := congrArg (fun g : T ⟶ X ↦ g.appTop a) hx
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
      simp [SetLike.mem_coe, RingHom.mem_ker, map_sub, this]
    have h1 : x.appTop (1 : Γ(X, ⊤)) = 0 := hle (h ▸ Submodule.mem_top)
    simp at h1
  · -- otherwise the fixed locus `Spec (Γ(X, ⊤) ⧸ I)` is a nonempty scheme of fixed points
    intro h
    by_contra hI
    let I := Ideal.span (Set.range fun a : Γ(X, ⊤) ↦ f.appTop a - a)
    have : Nontrivial (Γ(X, ⊤) ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
    refine (h (Spec (.of (Γ(X, ⊤) ⧸ I)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ X.isoSpec.inv) ?_).false
      (Nonempty.some inferInstance)
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext a
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨a, rfl⟩)

/-- **A group acting on a scheme acts on its global functions**, by pullback along inverses:
`g • a = (σ g⁻¹)^*(a)`. Pullback reverses composition, so pulling back along inverses makes this a
left action. For affine `X`, this is the ring action whose invariant quotient
`TauCeti.AffineInvariantQuotient` forms. -/
@[instance_reducible]
noncomputable def Scheme.globalSectionsMulSemiringAction {X : Scheme.{u}} {G : Type*} [Group G]
    (σ : G →* Aut X) : MulSemiringAction G Γ(X, ⊤) where
  smul g a := (σ g⁻¹).asIso.hom.appTop a
  -- In the two proofs below, `g • a` is `(σ g⁻¹)^*(a)` by the `smul` field above, and `show`
  -- states the goal in that form.
  one_smul a := show (σ 1⁻¹).asIso.hom.appTop a = a by simp
  mul_smul g h a := show (σ (g * h)⁻¹).asIso.hom.appTop a =
      (σ g⁻¹).asIso.hom.appTop ((σ h⁻¹).asIso.hom.appTop a) by
    simp only [mul_inv_rev, map_mul, Aut.mul_asIso, Iso.trans_hom, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply]
  smul_zero g := map_zero _
  smul_add g := map_add _
  smul_one g := map_one _
  smul_mul g := map_mul _

/-- Under `Scheme.globalSectionsMulSemiringAction σ`, `g` acts on a global function by pullback
along `σ g⁻¹`. -/
@[simp]
theorem Scheme.globalSectionsMulSemiringAction_smul_def {X : Scheme.{u}} {G : Type*} [Group G]
    (σ : G →* Aut X) (g : G) (a : Γ(X, ⊤)) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    g • a = (σ g⁻¹).asIso.hom.appTop a :=
  (rfl)

open Pointwise in
/-- For the action of `G` on global functions by `g • a = (σ g⁻¹)^*(a)`, the point of
`Spec Γ(X, ⊤)` under `σ g x` has prime ideal the translate by `g` of that of `x`: a function
vanishes at `σ g x` exactly when its translate by `g⁻¹` vanishes at `x`. -/
theorem Scheme.toSpecΓ_apply_asIdeal_eq_smul {X : Scheme.{u}} {G : Type*} [Group G]
    (σ : G →* Aut X) (g : G) (x : X) :
    letI := Scheme.globalSectionsMulSemiringAction σ
    (X.toSpecΓ ((σ g).asIso.hom x)).asIdeal = g • (X.toSpecΓ x).asIdeal := by
  let _ := Scheme.globalSectionsMulSemiringAction σ
  have h := congr($(Scheme.toSpecΓ_naturality (σ g).asIso.hom) x)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  ext a
  have hc := PrimeSpectrum.comap_asIdeal (σ g).asIso.hom.appTop.hom (X.toSpecΓ x)
  rw [h, Spec.map_apply, hc, Ideal.mem_comap, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    Scheme.globalSectionsMulSemiringAction_smul_def, inv_inv]

/-- For arbitrary commutative rings, a spectral map is an isomorphism over `D(r)` exactly
when the induced map between the localizations away from `r` and its image is bijective. -/
theorem isIso_SpecMap_morphismRestrict_basicOpen_iff {R S : CommRingCat.{u}}
    (f : R ⟶ S) (r : R) :
    IsIso (Spec.map f ∣_ PrimeSpectrum.basicOpen r) ↔
      Function.Bijective (Localization.awayMap f.hom r) :=
  ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (SpecMapRestrictBasicOpenIso f r)).trans isIso_SpecMap_iff

/-- **`Spec` of an intermediate ring of a localization.** Let `S` be a localization of `R` away
from `a`, and let `B` be an `R`-algebra whose map to `S` is injective, for instance an
`R`-subalgebra of `S`. Then `Spec B ⟶ Spec R` restricts to an isomorphism over the basic open
`D(a)`. -/
theorem isIso_SpecMap_morphismRestrict_basicOpen_of_injective {R B : Type u} {S : Type*}
    [CommRing R] [CommRing B] [CommSemiring S] [Algebra R B] [Algebra B S] [Algebra R S]
    [IsScalarTower R B S] (a : R) [IsLocalization.Away a S]
    (h : Function.Injective (algebraMap B S)) :
    IsIso (Spec.map (CommRingCat.ofHom (algebraMap R B)) ∣_ PrimeSpectrum.basicOpen a) := by
  exact (isIso_SpecMap_morphismRestrict_basicOpen_iff
    (CommRingCat.ofHom (algebraMap R B)) a).mpr
    (IsLocalization.Away.map_bijective_of_injective_algebraMap_localization a h)

/-- On an affine open `U`, the basic open of `f ∈ Γ(X, U)` is covered by the basic opens of a set
`s` of functions on `U` iff `f` lies in the radical of the ideal generated by `s`. -/
theorem IsAffineOpen.basicOpen_le_iSup_basicOpen_iff {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {s : Set Γ(X, U)} {f : Γ(X, U)} :
    X.basicOpen f ≤ ⨆ g ∈ s, X.basicOpen g ↔ f ∈ (Ideal.span s).radical := by
  have key (p : Spec Γ(X, U)) (g : Γ(X, U)) :
      hU.fromSpec p ∈ X.basicOpen g ↔ g ∉ p.asIdeal := by
    rw [← Scheme.Hom.mem_preimage, hU.fromSpec_preimage_basicOpen]
    rfl
  rw [← Ideal.span_singleton_le_iff_mem, ← PrimeSpectrum.zeroLocus_subset_zeroLocus_iff,
    PrimeSpectrum.zeroLocus_span, PrimeSpectrum.zeroLocus_span]
  constructor
  · intro h p hp
    by_contra hf
    obtain ⟨g, hg, hpg⟩ : ∃ g ∈ s, hU.fromSpec p ∈ X.basicOpen g := by
      simpa using h ((key p f).2 fun h' ↦ hf (Set.singleton_subset_iff.2 h'))
    exact (key p g).1 hpg (hp hg)
  · intro h x hx
    obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by
      rw [hU.range_fromSpec]
      exact X.basicOpen_le f hx
    have : p ∉ PrimeSpectrum.zeroLocus s := fun hp ↦
      (key p f).1 hx (Set.singleton_subset_iff.1 (h hp))
    obtain ⟨g, hg, hpg⟩ := Set.not_subset.1 this
    simpa using ⟨g, hg, (key p g).2 hpg⟩

/-- On an affine open `U`, the basic opens `D(g) ⊆ D(f)` lying in a covering sieve of the basic open
`D(f)` of `f ∈ Γ(X, U)` are defined by functions `g` on `U` whose ideal has `f` in its radical. -/
theorem IsAffineOpen.mem_radical_span_setOf_basicOpen_mem_sieve {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) {S : Sieve (X.basicOpen f)}
    (hS : S ∈ Opens.grothendieckTopology X (X.basicOpen f)) :
    f ∈ (Ideal.span
      {g : Γ(X, U) | ∃ h : X.basicOpen g ≤ X.basicOpen f, S (homOfLE h)}).radical := by
  rw [← hU.basicOpen_le_iSup_basicOpen_iff]
  intro x hx
  obtain ⟨V, i, hi, hxV⟩ := hS x hx
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ (X.basicOpen_le f (i.le hxV))
  simp only [TopologicalSpace.Opens.mem_iSup]
  exact ⟨g, ⟨hgV.trans i.le, S.downward_closed hi (homOfLE hgV)⟩, hxg⟩

/-- The map `Spec R ⟶ U ⊆ S` induced by the structure map of a `Γ(S, U)`-algebra `R` on an
affine open `U` sends a point `u` of `Spec R` over the prime `s` of `Γ(S, U)` to `s`. -/
theorem IsAffineOpen.spec_algebraMap_comp_fromSpec_apply {S : Scheme.{u}} {U : S.Opens}
    (hU : IsAffineOpen U) {s : S} (hs : s ∈ U) (R : Type u) [CommRing R] [Algebra Γ(S, U) R]
    (u : Spec ↧R) [u.asIdeal.LiesOver (hU.primeIdealOf ⟨s, hs⟩).asIdeal] :
    (Spec.map (CommRingCat.ofHom (algebraMap Γ(S, U) R)) ≫ hU.fromSpec) u = s := by
  rw [Scheme.Hom.comp_apply]
  refine Eq.trans ?_ (hU.fromSpec_primeIdealOf ⟨s, hs⟩)
  congr 1
  exact PrimeSpectrum.ext <| (congrArg PrimeSpectrum.asIdeal
    (Spec.map_apply (CommRingCat.ofHom (algebraMap Γ(S, U) R)) u)).trans
    (Ideal.over_def u.asIdeal _).symm

/-- Uniqueness of the point `g v` of `g(D(e))` over `u`: if an open immersion `g` from `Spec A`
into a scheme `Y` over `Spec R` is compatible with `R → A`, a point `g z` of `g(D(e))` over `u`
has `z` over the prime `u` with `e ∉ z`, so `z = v` if `v` is the only such prime. -/
theorem Scheme.Hom.eq_of_comp_eq_of_forall_liesOver_eq {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {Y : Scheme.{u}} (p : Y ⟶ Spec ↧R) (g : Spec ↧A ⟶ Y) [IsOpenImmersion g]
    (hgp : g ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R A)))
    (e : A) (u : Spec ↧R) (v : Spec ↧A)
    (huniq : ∀ P'' : Ideal A, P''.IsPrime → P''.LiesOver u.asIdeal → e ∉ P'' → P'' = v.asIdeal)
    (hv : g v ∈ g ''ᵁ PrimeSpectrum.basicOpen e) (w : g ''ᵁ PrimeSpectrum.basicOpen e)
    (hw : p w.val = u) : w = ⟨g v, hv⟩ := by
  obtain ⟨z, hz, hzw⟩ := w.property
  have hzu : Spec.map (CommRingCat.ofHom (algebraMap R A)) z = u := by
    rw [← hgp, Scheme.Hom.comp_apply]
    exact hzw.symm ▸ hw
  have : z.asIdeal.LiesOver u.asIdeal :=
    ⟨congr(($hzu).asIdeal).symm.trans (congrArg PrimeSpectrum.asIdeal (Spec.map_apply _ z))⟩
  obtain rfl : z = v := PrimeSpectrum.ext (huniq z.asIdeal z.isPrime this hz)
  exact Subtype.ext hzw.symm

/-- Let `j : Y ⟶ X` be an open immersion and `U` a quasi-compact and quasi-separated open of `X`,
for instance an affine open, whose intersection with the image of `j` is the basic open of
`s ∈ Γ(X, U)`. Then the sections of `Y` over `j⁻¹ U` are the localization `Γ(X, U)_s`, as a
`Γ(X, U)`-algebra through `j`. -/
theorem Scheme.Hom.isLocalization_app_of_inf_opensRange_eq {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] {U : X.Opens} (hU : IsCompact (U : Set X))
    (hU' : IsQuasiSeparated (U : Set X)) {s : Γ(X, U)} (h : U ⊓ j.opensRange = X.basicOpen s) :
    letI := (j.app U).hom.toAlgebra
    IsLocalization.Away s Γ(Y, j ⁻¹ᵁ U) := by
  let := (j.app U).hom.toAlgebra
  have := isLocalization_basicOpen_of_qcqs hU hU' s
  -- The image `j (j⁻¹ U) = U ∩ j(Y)` is the basic open `D(s)`.
  have e : j ''ᵁ j ⁻¹ᵁ U = X.basicOpen s := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_comm, h]
  -- Transport along `Γ(X, D(s)) = Γ(X, j (j⁻¹ U)) ≅ Γ(Y, j⁻¹ U)`, which is compatible with the
  -- maps from `Γ(X, U)` by `Scheme.Hom.app_appIso_inv`.
  have key : X.presheaf.map (homOfLE (X.basicOpen_le s)).op ≫ X.presheaf.map (eqToHom e).op =
      j.app U ≫ (j.appIso (j ⁻¹ᵁ U)).inv := by
    rw [j.app_appIso_inv, ← Functor.map_comp]
    rfl
  refine IsLocalization.isLocalization_of_algEquiv (.powers s) (AlgEquiv.ofCommutes
    (e := (X.presheaf.mapIso (eqToIso e).op ≪≫ j.appIso (j ⁻¹ᵁ U)).commRingCatIsoToRingEquiv)
    fun x ↦ ?_)
  calc _ = (j.appIso (j ⁻¹ᵁ U)).hom ((j.appIso (j ⁻¹ᵁ U)).inv (j.app U x)) :=
        congrArg (j.appIso (j ⁻¹ᵁ U)).hom congr($(key).hom x)
    _ = _ := (j.appIso (j ⁻¹ᵁ U)).inv_hom_id_apply _

/-- Let `ι : W ⟶ U` be a quasi-compact open of an affine scheme and `D(b) ⊆ U` a basic open
contained in `W`. Then restriction of functions `Γ(U) → Γ(W)` becomes bijective after inverting
`b`: both sides are the functions on `D(b)`. -/
lemma Scheme.Hom.bijective_awayMap_appTop_of_basicOpen_le {W U : Scheme.{u}} [IsAffine U]
    (ι : W ⟶ U) [IsOpenImmersion ι] [CompactSpace W] (b : Γ(U, ⊤))
    (hb : U.basicOpen b ≤ ι.opensRange) :
    Function.Bijective (Localization.awayMap ι.appTop.hom b) := by
  have : QuasiSeparatedSpace W := quasiSeparatedSpace_of_quasiSeparated ι
  let L := Γ(W, W.basicOpen (ι.appTop b))
  let : Algebra Γ(W, ⊤) L := (W.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have : IsLocalization.Away (ι.appTop b) L :=
    isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ _
  let : Algebra Γ(U, ⊤) L := ((algebraMap Γ(W, ⊤) L).comp ι.appTop.hom).toAlgebra
  refine (IsLocalization.Away.map_bijective_iff (L := L) ι.appTop.hom b rfl).mpr ?_
  have hpre : ι ⁻¹ᵁ U.basicOpen b = W.basicOpen (ι.appTop b) := Scheme.preimage_basicOpen_top ι b
  have : IsIso (ι.app (U.basicOpen b)) := ι.isIso_app _ hb
  let e : Γ(U, U.basicOpen b) ≅ L :=
    asIso (ι.app (U.basicOpen b)) ≪≫ W.presheaf.mapIso (eqToIso hpre.symm).op
  let : Algebra Γ(U, ⊤) Γ(U, U.basicOpen b) :=
    (U.presheaf.map (homOfLE le_top).op).hom.toAlgebra
  have : IsLocalization.Away b Γ(U, U.basicOpen b) :=
    (isAffineOpen_top U).isLocalization_basicOpen b
  -- `e` is compatible with the restrictions from `Γ(U)`, by naturality of `ι.app`.
  have he : U.presheaf.map (homOfLE le_top).op ≫ e.hom =
      ι.appTop ≫ W.presheaf.map (homOfLE le_top).op := by
    simp only [e, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
      ι.naturality_assoc, ← Functor.map_comp]
    -- The two restrictions `W ⟶ W.basicOpen (ι.appTop b)` agree, as `W.Opens` is a preorder.
    congr 1
  refine IsLocalization.isLocalization_of_algEquiv (.powers b)
    (AlgEquiv.ofCommutes e.commRingCatIsoToRingEquiv fun x ↦ ?_)
  simpa [RingHom.algebraMap_toAlgebra, ← Iso.commRingCatIsoToRingEquiv_toRingHom] using
    congr($he x)

end AlgebraicGeometry

open AlgebraicGeometry

namespace CommRingCat

/-- A natural number is a unit in the global sections of an affine spectrum exactly when it is
a unit in the defining ring. -/
@[simp]
theorem isUnit_natCast_ΓSpec_iff (R : CommRingCat.{u}) (n : ℕ) :
    IsUnit (n : Γ(Spec R, ⊤)) ↔ IsUnit (n : R) := by
  simpa only [map_natCast] using
    (MulEquiv.isUnit_map (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm (x := (n : R)))

/-- An integer is a unit in the global sections of an affine spectrum exactly when it is a unit
in the defining ring. -/
@[simp]
theorem isUnit_intCast_ΓSpec_iff (R : CommRingCat.{u}) (m : ℤ) :
    IsUnit (m : Γ(Spec R, ⊤)) ↔ IsUnit (m : R) := by
  simpa only [map_intCast] using
    (MulEquiv.isUnit_map (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.symm (x := (m : R)))

end CommRingCat

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

/-- A commutative square of commutative rings `b ∘ a = d ∘ c` gives a commutative square of their
spectra, `Spec b ≫ Spec a = Spec d ≫ Spec c`. -/
lemma commSq_SpecMap_ofHom {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing U] {a : R →+* S} {b : S →+* T} {c : R →+* U} {d : U →+* T}
    (h : b.comp a = d.comp c) :
    CommSq (Spec.map (CommRingCat.ofHom b)) (Spec.map (CommRingCat.ofHom d))
      (Spec.map (CommRingCat.ofHom a)) (Spec.map (CommRingCat.ofHom c)) :=
  ⟨by rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    h]⟩

/-- Let `j : T ⟶ S` be a morphism to an affine scheme, `Y` a scheme over `S` and `Y'` an affine
scheme over `S`. If restriction of global sections `Γ(Y, 𝒪) → Γ(Y ×_S T, 𝒪)` is an isomorphism,
then base change along `j` is a bijection from morphisms `Y ⟶ Y'` over `S` to morphisms
`Y ×_S T ⟶ Y' ×_S T` over `T`. -/
theorem overPullback_map_bijective_of_isIso_appTop {S T : Scheme.{u}} [IsAffine S] (j : T ⟶ S)
    {Y Y' : Over S} [IsAffine Y'.left] (h : IsIso (Limits.pullback.fst Y.hom j).appTop) :
    Function.Bijective (fun g : Y ⟶ Y' ↦ (Over.pullback j).map g) := by
  set e := Limits.pullback.fst Y.hom j
  have := h
  -- The base change of `g` is determined by its composite with the first projection.
  have hmap (g : Y ⟶ Y') : ((Over.pullback j).map g).left ≫ Limits.pullback.fst Y'.hom j =
      e ≫ g.left :=
    Limits.pullback.lift_fst _ _ _
  refine ⟨fun g g' hgg' ↦ ?_, fun φ ↦ ?_⟩
  · refine Over.OverMorphism.ext (e.eq_of_comp_eq_of_mono_appTop ?_)
    rw [← hmap, ← hmap]
    exact congrArg (fun k ↦ k.left ≫ Limits.pullback.fst Y'.hom j) hgg'
  -- The composite `χ : Y ×_S T ⟶ Y'` extends along `e`, which is an isomorphism on functions.
  set φ' : Limits.pullback Y.hom j ⟶ Limits.pullback Y'.hom j := φ.left
  have hw : φ' ≫ Limits.pullback.snd Y'.hom j = Limits.pullback.snd Y.hom j :=
    Over.w φ
  set χ := φ' ≫ Limits.pullback.fst Y'.hom j with hχ
  let ψ : Y.left ⟶ Y'.left := (e.precompEquivOfIsIsoAppTop Y'.left).symm χ
  have hψ : e ≫ ψ = χ := e.comp_precompEquivOfIsIsoAppTop_symm_apply _ _
  have hψS : ψ ≫ Y'.hom = Y.hom := e.eq_of_comp_eq_of_mono_appTop <| by
    calc e ≫ ψ ≫ Y'.hom = φ' ≫ Limits.pullback.snd Y'.hom j ≫ j := by
          rw [reassoc_of% hψ, hχ, Category.assoc, Limits.pullback.condition]
      _ = Limits.pullback.snd Y.hom j ≫ j := by rw [reassoc_of% hw]
      _ = e ≫ Y.hom := Limits.pullback.condition.symm
  refine ⟨Over.homMk ψ hψS, Over.OverMorphism.ext ?_⟩
  dsimp only
  apply Limits.pullback.hom_ext
  · exact (hmap _).trans hψ
  · exact (Limits.pullback.lift_snd _ _ _).trans hw.symm

/-- Let `f : R ⟶ S` be a ring map and `W` an open of `Spec S` from which `S` is recovered: the
restriction `Γ(Spec S, ⊤) → Γ(W, ⊤)` is bijective. If a scheme `X` over `Spec R` is identified
with `W` over `Spec R`, then the map `R → Γ(X, ⊤)` induced by `X ⟶ Spec R` is `f` followed by
an isomorphism. -/
theorem Spec.exists_isIso_appTop_eq_comp_of_bijective {R S : CommRingCat.{u}} (f : R ⟶ S)
    {X : Scheme.{u}} (p : X ⟶ Spec R) (W : (Spec S).Opens)
    (hW : Function.Bijective W.ι.appTop) (e : X ≅ W.toScheme)
    (he : e.hom ≫ W.ι ≫ Spec.map f = p) :
    ∃ σ : S ⟶ Γ(X, ⊤), IsIso σ ∧ (Scheme.ΓSpecIso R).inv ≫ p.appTop = f ≫ σ := by
  have : IsIso W.ι.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr hW
  have : IsIso e.hom.appTop := Scheme.Γ.map_isIso e.hom.op
  refine ⟨(Scheme.ΓSpecIso S).inv ≫ W.ι.appTop ≫ e.hom.appTop, inferInstance, ?_⟩
  simp only [← he, Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_inv_naturality_assoc]

/-- If an open subscheme `U` of `Spec A` is the basic open `D(t)`, its ring of functions is the
localization `A_t`, as an `A`-algebra through restriction from `Spec A`. -/
theorem Spec.isLocalization_away_of_eq_basicOpen {A : Type u} [CommRing A]
    {U : (Spec (.of A)).Opens} {t : A} (ht : U = PrimeSpectrum.basicOpen t) :
    letI := ((Scheme.ΓSpecIso (.of A)).inv ≫ U.ι.appTop).hom.toAlgebra
    IsLocalization.Away t Γ(U.toScheme, ⊤) := by
  let : Algebra Γ(Spec (.of A), ⊤) Γ(Spec (.of A), U.ι ''ᵁ ⊤) :=
    ((Spec (.of A)).presheaf.map (homOfLE le_top : U.ι ''ᵁ ⊤ ⟶ ⊤).op).hom.toAlgebra
  -- Over `Γ(Spec A, ⊤)`, this is the localization of an affine scheme at a basic open.
  have : IsLocalization.Away ((Scheme.ΓSpecIso (.of A)).inv t) Γ(Spec (.of A), U.ι ''ᵁ ⊤) :=
    (isAffineOpen_top (Spec (.of A))).isLocalization_of_eq_basicOpen _ (homOfLE le_top)
      (by rw [Scheme.Opens.ι_image_top, basicOpen_eq_of_affine]; exact ht)
  -- Transport the base ring along `Γ(Spec A, ⊤) ≅ A`.
  have := IsLocalization.isLocalization_of_base_ringEquiv
    (.powers ((Scheme.ΓSpecIso (.of A)).inv t)) Γ(Spec (.of A), U.ι ''ᵁ ⊤)
    (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
  have he : (Scheme.ΓSpecIso (.of A)).commRingCatIsoToRingEquiv
      ((Scheme.ΓSpecIso (.of A)).inv t) = t := (Scheme.ΓSpecIso (.of A)).inv_hom_id_apply t
  -- The transported algebra structure is restriction precomposed with `(ΓSpecIso A).inv`, which is
  -- the algebra structure of the statement by definition.
  rwa [Submonoid.map_powers, he] at this

/-- Let `U` be a quasi-compact open subscheme of `Spec R` and `f : V ⟶ U` an affine morphism. If
an `R`-algebra `B` with a map `h : B ⟶ Γ(V, ⊤)` exhibits `Γ(V, ⊤)` as the pushout
`Γ(U, ⊤) ⊗[R] B`, then `V` is the restriction of `Spec B` to `U`, with `V ⟶ Spec B` induced by
`h`. -/
theorem Spec.isPullback_toSpecΓ_of_isPushout {R : CommRingCat.{u}} {U : (Spec R).Opens}
    [CompactSpace U] {V : Scheme.{u}} (f : V ⟶ U) [IsAffineHom f] {B : CommRingCat.{u}}
    {g : R ⟶ B} {h : B ⟶ Γ(V, ⊤)}
    (H : IsPushout ((Scheme.ΓSpecIso R).inv ≫ U.ι.appTop) g f.appTop h) :
    IsPullback f (V.toSpecΓ ≫ Spec.map h) U.ι (Spec.map g) := by
  have : U.toScheme.IsQuasiAffine := Scheme.IsQuasiAffine.of_isImmersion U.ι
  -- `V` is the restriction of `Spec Γ(V, ⊤)` to `U`, and `Spec Γ(V, ⊤)` that of `Spec B`.
  have hU : U.toScheme.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso R).inv ≫ U.ι.appTop) = U.ι := by
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  simpa only [hU] using
    (Scheme.isPullback_toSpecΓ_toSpecΓ f).paste_vert (isPullback_SpecMap_of_isPushout _ _ _ _ H)

/-- Let `p : Y ⟶ Spec R` be a morphism from a quasi-compact quasi-separated scheme, `r ∈ R`, and
`j : Z ⟶ Y` an open immersion onto the preimage of the basic open `D(r)`. Then `Γ(Z, ⊤)` is the
localization of `Γ(Y, ⊤)` away from the image of `r`, as a `Γ(Y, ⊤)`-algebra through `j`. -/
theorem Spec.isLocalization_away_of_opensRange_eq {R : CommRingCat.{u}} {Y Z : Scheme.{u}}
    [CompactSpace Y] [QuasiSeparatedSpace Y] (p : Y ⟶ Spec R) (j : Z ⟶ Y) [IsOpenImmersion j]
    {r : R} (hj : j.opensRange = p ⁻¹ᵁ PrimeSpectrum.basicOpen r) :
    letI := j.appTop.hom.toAlgebra
    IsLocalization.Away (((Scheme.ΓSpecIso R).inv ≫ p.appTop) r) Γ(Z, ⊤) :=
  j.isLocalization_app_of_inf_opensRange_eq isCompact_univ isQuasiSeparated_univ <| by
    rw [top_inf_eq, hj, ← basicOpen_eq_of_affine, Scheme.preimage_basicOpen_top,
      CommRingCat.comp_apply]

/-- Let `f : V ⟶ U` be a morphism from a quasi-compact quasi-separated scheme to an open subscheme
`U` of `Spec R`, and `r ∈ R`. The functions on the part of `V` over the basic open `D(r)` are the
localization of `Γ(V, ⊤)` away from the image of `r`, as a `Γ(V, ⊤)`-algebra by restriction. -/
theorem Spec.isLocalization_away_pullback_fst_ι_basicOpen {R : CommRingCat.{u}}
    {U : (Spec R).Opens} {V : Scheme.{u}} [CompactSpace V] [QuasiSeparatedSpace V] (f : V ⟶ U)
    (r : R) :
    letI := (Limits.pullback.fst f (U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r).ι).appTop.hom.toAlgebra
    IsLocalization.Away (((Scheme.ΓSpecIso R).inv ≫ (f ≫ U.ι).appTop) r)
      Γ(Limits.pullback f (U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r).ι, ⊤) :=
  Spec.isLocalization_away_of_opensRange_eq (f ≫ U.ι) _ <| by
    rw [Scheme.Hom.opensRange_pullbackFst, Scheme.Opens.opensRange_ι]
    exact (Scheme.Hom.comp_preimage f U.ι _).symm

/-- Let `U` be an open subscheme of `Spec R`, `f : V ⟶ U` an affine morphism from a quasi-compact
scheme, and `r ∈ R` with `D(r) ⊆ U`. If an `R`-algebra `B` with a map `h : B ⟶ Γ(V, ⊤)` of
`R`-algebras becomes isomorphic to `Γ(V, ⊤)` after inverting `r`, then the part of `V` over `D(r)`
is the restriction of `Spec B` to `D(r)`. -/
private theorem Spec.isPullback_pullback_ι_basicOpen_of_bijective_awayMap {R : CommRingCat.{u}}
    {U : (Spec R).Opens} {V : Scheme.{u}} [CompactSpace V] (f : V ⟶ U) [IsAffineHom f]
    {B : CommRingCat.{u}} {g : R ⟶ B} {h : B ⟶ Γ(V, ⊤)}
    (hgh : g ≫ h = (Scheme.ΓSpecIso R).inv ≫ (f ≫ U.ι).appTop) {r : R}
    (hr : PrimeSpectrum.basicOpen r ≤ U)
    (hs : Function.Bijective (Localization.awayMap h.hom (g r))) :
    IsPullback (Limits.pullback.snd f (U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r).ι)
      (Limits.pullback.fst f (U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r).ι ≫ V.toSpecΓ ≫ Spec.map h)
      ((U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r).ι ≫ U.ι) (Spec.map g) := by
  have : QuasiSeparatedSpace V := quasiSeparatedSpace_of_quasiSeparated (f ≫ U.ι)
  set E : (Spec R).Opens := PrimeSpectrum.basicOpen r
  set D : U.toScheme.Opens := U.ι ⁻¹ᵁ E
  -- Apply the pushout criterion to the part of `V` over `D(r)`, a scheme over `W = D(r)`.
  let W := U.ι ''ᵁ D
  have hDr : W = E := (U.ι.image_preimage_eq_opensRange_inf E).trans <| by
    rw [Scheme.Opens.opensRange_ι, inf_eq_right]
    exact hr
  let e := U.ι.isoImage D
  have : CompactSpace W := isCompact_iff_compactSpace.mp <| by
    rw [hDr]; exact PrimeSpectrum.isCompact_basicOpen r
  let f' := Limits.pullback.snd f D.ι ≫ e.hom
  let h' := h ≫ (Limits.pullback.fst f D.ι).appTop
  have : IsAffineHom f' :=
    have : IsAffineHom (Limits.pullback.snd f D.ι) :=
      MorphismProperty.of_isPullback (P := @IsAffineHom.{u}) (.of_hasPullback _ _) ‹_›
    inferInstanceAs (IsAffineHom (Limits.pullback.snd f D.ι ≫ e.hom))
  have hpush : IsPushout ((Scheme.ΓSpecIso R).inv ≫ W.ι.appTop) g f'.appTop h' := by
    let := ((Scheme.ΓSpecIso R).inv ≫ W.ι.appTop).hom.toAlgebra
    let := h'.hom.toAlgebra
    have : IsLocalization.Away r Γ(W, ⊤) := Spec.isLocalization_away_of_eq_basicOpen hDr
    -- The part of `V` over `D(r)` has functions `Γ(V, ⊤)_r`, which is `B_r` by hypothesis.
    have : IsLocalization (Submonoid.map g.hom (.powers r)) Γ(Limits.pullback f D.ι, ⊤) := by
      let := (Limits.pullback.fst f D.ι).appTop.hom.toAlgebra
      have hK := Spec.isLocalization_away_pullback_fst_ι_basicOpen f r
      rw [← hgh, CommRingCat.comp_apply] at hK
      rw [Submonoid.map_powers]
      -- The algebra maps out of `Γ(V, ⊤)` and `B` are restriction and `h'`, by definition of
      -- `RingHom.toAlgebra`.
      exact (IsLocalization.Away.map_bijective_iff (L := Γ(Limits.pullback f D.ι, ⊤)) h.hom
        (g r) (CommRingCat.hom_comp h (Limits.pullback.fst f D.ι).appTop).symm).mp hs
    have hw : (Scheme.ΓSpecIso R).inv ≫ W.ι.appTop ≫ f'.appTop = g ≫ h' := by
      rw [← Scheme.Hom.comp_appTop, show f' ≫ W.ι = Limits.pullback.fst f D.ι ≫ f ≫ U.ι by
        simp [f', e, W, Limits.pullback.condition_assoc], Scheme.Hom.comp_appTop,
        reassoc_of% hgh]
    exact (CommRingCat.isPushout_of_isLocalization g.hom f'.appTop.hom
      congr(($hw).hom) (.powers r)).flip
  refine (Spec.isPullback_toSpecΓ_of_isPushout f' hpush).of_iso (Iso.refl _) e.symm (Iso.refl _)
    (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [f']
  · simp [h', Scheme.toSpecΓ_naturality_assoc]
  · simp [e]
  · simp

/-- Let `U` be a quasi-compact open subscheme of `Spec R`, covered by the basic opens `D(r)` for
`r` in a set `s`, and `f : V ⟶ U` an affine morphism. If an `R`-algebra `B` with a map
`h : B ⟶ Γ(V, ⊤)` of `R`-algebras becomes isomorphic to `Γ(V, ⊤)` after inverting each `r ∈ s`,
then `V` is the restriction of `Spec B` to `U`, with `V ⟶ Spec B` induced by `h`. -/
theorem Spec.isPullback_toSpecΓ_of_bijective_awayMap {R : CommRingCat.{u}}
    {U : (Spec R).Opens} [CompactSpace U] {V : Scheme.{u}} (f : V ⟶ U) [IsAffineHom f]
    {B : CommRingCat.{u}} {g : R ⟶ B} {h : B ⟶ Γ(V, ⊤)}
    (hgh : g ≫ h = (Scheme.ΓSpecIso R).inv ≫ (f ≫ U.ι).appTop) {s : Set R}
    (hU : U = ⨆ r : s, PrimeSpectrum.basicOpen r.val)
    (hs : ∀ r ∈ s, Function.Bijective (Localization.awayMap h.hom (g r))) :
    IsPullback f (V.toSpecΓ ≫ Spec.map h) U.ι (Spec.map g) := by
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace f
  let D (r : s) : U.toScheme.Opens := U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen r.val
  have hD : ⨆ r, D r = ⊤ := by
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hx : U.ι x ∈ ⨆ r : s, PrimeSpectrum.basicOpen r.val := hU ▸ x.property
    obtain ⟨r, hr⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨r, hr⟩
  -- Being a pullback is checked on the cover of `U` by the opens `D(r)`, whose members are the
  -- inclusions of the `D r` by definition.
  refine Scheme.isPullback_of_openCover _ _ _ _ (U.toScheme.openCoverOfIsOpenCover D hD)
    fun (r : s) ↦ Spec.isPullback_pullback_ι_basicOpen_of_bijective_awayMap f hgh ?_
      (hs r.val r.property)
  rw [hU]
  exact le_iSup (fun r : s ↦ (PrimeSpectrum.basicOpen r.val : (Spec R).Opens)) r

/-- Let `Y` be a quasi-compact quasi-separated scheme over `Spec R`, for instance an affine one,
`U` a quasi-compact open subscheme of `Spec R` and `r ∈ R` with `D(r) ⊆ U`. Restriction of
functions from `Y` to its part over `U` becomes bijective after inverting the image of `r`: both
sides are then the functions on the part of `Y` over `D(r)`. -/
theorem Spec.bijective_awayMap_appTop_pullback_fst_ι {R : CommRingCat.{u}}
    {U : (Spec R).Opens} [CompactSpace U] {Y : Scheme.{u}} [CompactSpace Y]
    [QuasiSeparatedSpace Y] (p : Y ⟶ Spec R) {r : R}
    (hr : PrimeSpectrum.basicOpen r ≤ U) :
    Function.Bijective (Localization.awayMap (Limits.pullback.fst p U.ι).appTop.hom
      (((Scheme.ΓSpecIso R).inv ≫ p.appTop) r)) := by
  let E : (Spec R).Opens := PrimeSpectrum.basicOpen r
  let D : U.toScheme.Opens := U.ι ⁻¹ᵁ E
  let P : Scheme.{u} := Limits.pullback p U.ι
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace (Limits.pullback.snd p U.ι)
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated (Limits.pullback.fst p U.ι)
  let i := Limits.pullback.fst (Limits.pullback.snd p U.ι) D.ι
  -- The functions on the part of `Y` over `D(r)` are a localization of the functions on its part
  -- over `U` ...
  let := i.appTop.hom.toAlgebra
  have hP := Spec.isLocalization_away_pullback_fst_ι_basicOpen (Limits.pullback.snd p U.ι) r
  rw [← Limits.pullback.condition, Scheme.Hom.comp_appTop, ← Category.assoc,
    CommRingCat.comp_apply] at hP
  -- ... and of `Γ(Y, ⊤)`, since this part is the basic open of `r` in `Y`.
  let := (i ≫ Limits.pullback.fst p U.ι).appTop.hom.toAlgebra
  have : IsLocalization.Away (((Scheme.ΓSpecIso R).inv ≫ p.appTop) r)
      Γ(Limits.pullback (Limits.pullback.snd p U.ι) D.ι, ⊤) :=
    Spec.isLocalization_away_of_opensRange_eq p _ <| by
      -- Its image in `Y` is the preimage of `U ⊓ D(r) = D(r)`.
      simpa [i, D, Scheme.Hom.opensRange_comp, Scheme.Hom.opensRange_pullbackFst,
        IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
          (IsPullback.of_hasPullback p U.ι).flip, Scheme.Hom.image_preimage_eq_opensRange_inf]
        using congrArg (p ⁻¹ᵁ ·) (inf_eq_right.mpr hr)
  exact (IsLocalization.Away.map_bijective_iff _ _
    congr(($(Scheme.Hom.comp_appTop i (Limits.pullback.fst p U.ι))).hom).symm).mpr this

open TensorProduct in
/-- For morphisms `f : X ⟶ T` and `g : Y ⟶ T` of `S`-schemes with `X` and `Y` affine and
`T ⟶ Spec Γ(T, 𝒪)` a monomorphism, for instance `T` quasi-affine, there is an affine fibre product
`Z` of `f` and `g`, with projections `p : Z ⟶ X` and `q : Z ⟶ Y`, and an isomorphism `κ` from its
global sections to the tensor product `Γ(X, 𝒪) ⊗[Γ(T, 𝒪)] Γ(Y, 𝒪)` under which `p` and `q` induce
the canonical ring maps `a ↦ a ⊗ₜ 1` and `b ↦ 1 ⊗ₜ b`. So `Z` is the spectrum of this tensor
product. The pushout structure on the tensor product and its two maps is Mathlib's
`CommRingCat.isPushout_tensorProduct`, and `κ` compares it with the pushout formed by the global
sections. -/
theorem exists_isAffine_isPullback_tensorProduct {S : Scheme.{u}} {T X Y : Over S}
    (f : X ⟶ T) (g : Y ⟶ T) [Mono T.left.toSpecΓ] [IsAffine X.left] [IsAffine Y.left] :
    letI := f.left.appTop.hom.toAlgebra
    letI := g.left.appTop.hom.toAlgebra
    ∃ (Z : Over S) (_ : IsAffine Z.left) (p : Z ⟶ X) (q : Z ⟶ Y)
      (κ : Γ(Z.left, ⊤) ≃+* Γ(X.left, ⊤) ⊗[Γ(T.left, ⊤)] Γ(Y.left, ⊤)),
      IsPullback p q f g ∧ (∀ a, κ (p.left.appTop a) = a ⊗ₜ 1) ∧
        ∀ b, κ (q.left.appTop b) = 1 ⊗ₜ b := by
  algebraize [f.left.appTop.hom, g.left.appTop.hom]
  -- `Z` is the fibre product over `S`; its underlying square of schemes is again a pullback.
  have hZ := IsPullback.of_hasPullback f g
  have hZ' : IsPullback (Limits.pullback.fst f g).left (Limits.pullback.snd f g).left
      f.left g.left := hZ.map (Over.forget S)
  have : IsAffineHom f.left := .of_comp f.left T.left.toSpecΓ
  -- The global sections of `Z` and the tensor product are both the pushout of the global sections
  -- of `X` and `Y`.
  have h := hZ'.isPushout_appTop_of_mono_toSpecΓ
  have h' := CommRingCat.isPushout_tensorProduct Γ(T.left, ⊤) Γ(X.left, ⊤) Γ(Y.left, ⊤)
  refine ⟨Limits.pullback f g, .of_isPullback hZ'.flip, Limits.pullback.fst f g,
    Limits.pullback.snd f g, (h.isoIsPushout _ _ h').commRingCatIsoToRingEquiv, hZ,
    fun a ↦ ?_, fun b ↦ ?_⟩
  · have ha := congr($(h.inl_isoIsPushout_hom _ _ h').hom a)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      Algebra.TensorProduct.includeLeftRingHom_apply] at ha
    rwa [← RingHom.coe_coe, Iso.commRingCatIsoToRingEquiv_toRingHom]
  · have hb := congr($(h.inr_isoIsPushout_hom _ _ h').hom b)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply] at hb
    rwa [← RingHom.coe_coe, Iso.commRingCatIsoToRingEquiv_toRingHom]

end TauCeti.AlgebraicGeometry

open scoped AlgebraicGeometry

/-- A finite subset of an affine open has a basic-open neighbourhood contained in any
prescribed open containing the subset. -/
theorem AlgebraicGeometry.IsAffineOpen.exists_basicOpen_superset_le
    {X : AlgebraicGeometry.Scheme} {V W : X.Opens} (hV : AlgebraicGeometry.IsAffineOpen V)
    {s : Set X} (hs : s.Finite) (hsV : s ⊆ V) (hsW : s ⊆ W) :
    ∃ r : Γ(X, V), s ⊆ X.basicOpen r ∧ X.basicOpen r ≤ W := by
  classical
  let _ := hs.fintype
  let primes : s → Ideal Γ(X, V) := fun x ↦ (hV.primeIdealOf ⟨x.val, hsV x.property⟩).asIdeal
  let sections : Set Γ(X, V) := {r | X.basicOpen r ≤ W}
  have hnot : ¬ (Ideal.span sections : Set Γ(X, V)) ⊆
      ⋃ P ∈ Set.range primes, (P : Set Γ(X, V)) := by
    rw [Ideal.subset_union_prime_finite (Set.finite_range primes) ⊤ ⊤ (by
      rintro _ ⟨x, rfl⟩ _ _
      exact (hV.primeIdealOf ⟨x.val, hsV x.property⟩).isPrime)]
    rintro ⟨P, ⟨x, rfl⟩, hle⟩
    obtain ⟨r, hrW, hrx⟩ := hV.exists_basicOpen_le ⟨x.val, hsW x.property⟩ (hsV x.property)
    exact (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x.val, hsV x.property⟩ r).mp hrx
      (hle (Ideal.subset_span hrW))
  obtain ⟨r, hrI, hr⟩ := Set.not_subset.mp hnot
  refine ⟨r, ?_, ?_⟩
  · intro x hx
    apply (hV.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hsV hx⟩ r).mpr
    intro h
    apply hr
    exact Set.mem_iUnion.mpr ⟨primes ⟨x, hx⟩,
      Set.mem_iUnion.mpr ⟨Set.mem_range_self _, h⟩⟩
  · exact (hV.basicOpen_le_iSup_basicOpen_iff.mpr
      (Ideal.le_radical hrI)).trans (iSup₂_le fun r hr ↦ hr)

/-- An affine morphism transfers a finite affine neighbourhood from the target, and the source
neighbourhood can be chosen inside any prescribed open containing the finite set. -/
theorem AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_superset_of_isAffineHom
    {X Y : AlgebraicGeometry.Scheme} (f : X ⟶ Y) [AlgebraicGeometry.IsAffineHom f]
    {s : Set X} {W : X.Opens} (hs : s.Finite) (hsW : s ⊆ W)
    (hY : ∃ V : Y.Opens, AlgebraicGeometry.IsAffineOpen V ∧ f '' s ⊆ V) :
    ∃ U : X.Opens, AlgebraicGeometry.IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W := by
  obtain ⟨V, hV, hsV⟩ := hY
  have hpre := hV.preimage f
  have hsPre : s ⊆ f ⁻¹ᵁ V := fun x hx ↦ f.mem_preimage.mpr
    (hsV (Set.mem_image_of_mem f hx))
  obtain ⟨r, hsr, hrW⟩ := hpre.exists_basicOpen_superset_le hs hsPre hsW
  exact ⟨X.basicOpen r, hpre.basicOpen r, hsr, hrW⟩

namespace AlgebraicGeometry

/-- An affine test morphism factors through the complement of a zero locus exactly
when the defining ideal becomes the unit ideal. -/
lemma Scheme.Hom.range_subset_compl_zeroLocus_iff {T W : Scheme.{u}} [IsAffine W]
    (a : W ⟶ T)
    (J : Ideal Γ(T, ⊤)) :
    Set.range a ⊆ (T.zeroLocus (U := ⊤) (J : Set Γ(T, ⊤)))ᶜ ↔ J.map a.appTop.hom = ⊤ := by
  have hpre : a ⁻¹' T.zeroLocus (U := ⊤) (J : Set Γ(T, ⊤)) =
      W.zeroLocus (U := ⊤) (a.appTop.hom '' (J : Set Γ(T, ⊤))) :=
    Scheme.preimage_zeroLocus a _
  have himage : (W.toSpecΓ : W → PrimeSpectrum Γ(W, ⊤)) ''
      W.zeroLocus (U := ⊤) (a.appTop.hom '' (J : Set Γ(T, ⊤))) =
        PrimeSpectrum.zeroLocus (a.appTop.hom '' (J : Set Γ(T, ⊤))) :=
    W.toSpecΓ_image_zeroLocus _
  rw [Set.subset_compl_iff_disjoint_left, ← Set.preimage_eq_empty_iff, hpre,
    ← Set.image_eq_empty (f := (W.toSpecΓ : W → PrimeSpectrum Γ(W, ⊤))), himage,
    ← PrimeSpectrum.zeroLocus_span, ← Ideal.map_span, Ideal.span_eq]
  exact PrimeSpectrum.zeroLocus_empty_iff_eq_top

end AlgebraicGeometry

/-- The inverse image of a closed subset `Z = V(I)` under an affine scheme map is the
zero locus of the image ideal. -/
lemma TopologicalSpace.Closeds.coe_preimage_specMap_eq_zeroLocus_map
    {A B : CommRingCat.{u}} (Z : Closeds (Spec A)) (I : Ideal A)
    (hZ : (Z : Set (Spec A)) = PrimeSpectrum.zeroLocus I) (φ : A ⟶ B) :
    (Z.preimage (Spec.map φ).continuous : Set (Spec B)) =
      PrimeSpectrum.zeroLocus (I.map φ.hom) := by
  -- On prime spectra the underlying map is contraction of prime ideals.
  exact (congrArg (fun s : Set (Spec A) ↦ PrimeSpectrum.comap φ.hom ⁻¹' s) hZ).trans
    (by rw [PrimeSpectrum.preimage_comap_zeroLocus, Ideal.map, PrimeSpectrum.zeroLocus_span])
