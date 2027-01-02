/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.KrullDimension
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.KrullDimension.Field
import TauCeti.AlgebraicGeometry.Morphisms.Affine.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.RingTheory.KrullDimension.Integral

/-!
# Proper morphisms, integrality over affine opens, and affine schemes

A morphism of affine schemes `Spec S ⟶ Spec R` is proper exactly when `S` is a finite
`R`-module. This is the affine case of Mathlib's characterization of finite morphisms as the
proper affine ones (`AlgebraicGeometry.IsFinite.iff_isProper_and_isAffineHom`), combined with
the description of finite morphisms of affine schemes
(`AlgebraicGeometry.IsFinite.SpecMap_iff`).

For example, the affine line `Spec R[t] ⟶ Spec R` over a nonzero ring is not proper, since
`R[t]` is not a finite `R`-module.

Over a field, a preconnected scheme that is both affine and universally closed has at most one
point (`AlgebraicGeometry.Scheme.Hom.subsingleton_of_isAffine_of_universallyClosed`): its global
functions are integral over the field (`AlgebraicGeometry.isIntegral_appTop_of_universallyClosed`),
and two distinct points would be separated by a clopen set pulled back from the discrete spectrum
of a finite-dimensional subalgebra. So a connected scheme of positive dimension that is proper over
a field, such as a proper curve, is not affine, and none of its affine opens is the whole scheme
(`AlgebraicGeometry.IsAffineOpen.ne_top_of_universallyClosed`). More generally, in a scheme
universally closed over a field, every closed subset contained in an affine open has Krull dimension
at most zero (`AlgebraicGeometry.IsAffineOpen.topologicalKrullDim_le_zero_of_subset`): the global
functions of the closed subscheme it supports are again integral over the field. If such a subset
is preconnected, it has at most one point
(`AlgebraicGeometry.IsAffineOpen.subsingleton_of_isPreconnected_of_subset`).

A preimmersion `f : X ⟶ Y` into a separated scheme over `S` is a closed immersion when the
composite `X ⟶ S` is universally closed
(`AlgebraicGeometry.IsClosedImmersion.of_comp_of_isSeparated`).

A separated, locally finite type morphism is proper if its composite with a surjective
morphism on the source is universally closed
(`AlgebraicGeometry.IsProper.of_comp_surjective`). For `f : X ⟶ Y` proper and `Z` separated over
`S`, the morphism `pullback.lift f g hg : X ⟶ Y ×_S Z`, such as the graph of `g : X ⟶ Z`, is proper
(`AlgebraicGeometry.IsProper.pullback_lift`).

In a commutative square `p ≫ g = f ≫ i` with `p` surjective and `g` locally of finite type,
if `p` and `i` are proper, then `g` is proper if and only if `f` is proper
(`AlgebraicGeometry.IsProper.iff_of_commSq`).

For a universally closed morphism `f : X ⟶ Y` and an affine open `U ⊆ Y`, the ring map
`Γ(Y, U) ⟶ Γ(X, f⁻¹U)` is integral
(`AlgebraicGeometry.Scheme.Hom.isIntegral_app_of_universallyClosed`). This is Mathlib's
`AlgebraicGeometry.isIntegral_appTop_of_universallyClosed` applied to the restriction of `f`
over `U`; it holds without finiteness or Noetherian hypotheses.

An open subscheme whose inclusion is a closed immersion is proper over every base over which
the ambient scheme is proper (`AlgebraicGeometry.Scheme.Opens.isProper_over`). More generally,
a scheme with a proper morphism over `S` to a scheme proper over `S` is proper over `S`
(`AlgebraicGeometry.Scheme.Hom.isProper_over`). A morphism over `S` from a scheme proper over `S`
to one separated over `S` is proper (`AlgebraicGeometry.Scheme.Hom.isProper_of_isOver`), and it is a
closed immersion if it is a monomorphism (`CategoryTheory.Over.Hom.isClosedImmersion_left`).
-/

public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- A preimmersion into a separated scheme over the base is closed if its composite with
the target structure morphism is universally closed. -/
theorem IsClosedImmersion.of_comp_of_isSeparated {X Y S : Scheme.{u}} (f : X ⟶ Y)
    (g : Y ⟶ S) [IsPreimmersion f] [IsSeparated g] [UniversallyClosed (f ≫ g)] :
    IsClosedImmersion f := by
  have := UniversallyClosed.of_comp_of_isSeparated f g
  exact IsClosedImmersion.of_isPreimmersion f f.isClosedMap.isClosed_range

/-- A separated, locally finite type morphism is proper if its composite with a surjective
morphism on the source is universally closed. -/
theorem IsProper.of_comp_surjective {W X S : Scheme.{u}}
    (a : W ⟶ X) (p : X ⟶ S)
    [Surjective a] [UniversallyClosed (a ≫ p)] [IsSeparated p] [LocallyOfFiniteType p] :
    IsProper p := by
  have := UniversallyClosed.of_comp_surjective a p
  exact ⟨⟩

/-- If `p` is surjective, `p` and `i` are proper and `g` is locally of finite type, then
`g` is proper if and only if `f` is proper in a commutative square. -/
theorem IsProper.iff_of_commSq {X Y X' Y' : Scheme.{u}}
    {p : X ⟶ X'} {i : Y ⟶ Y'} {f : X ⟶ Y} {g : X' ⟶ Y'}
    [Surjective p] [IsProper p] [IsProper i] [LocallyOfFiniteType g]
    (h : p ≫ g = f ≫ i) : IsProper g ↔ IsProper f := by
  constructor
  · intro
    have : IsProper (f ≫ i) := by rw [← h]; infer_instance
    exact IsProper.of_comp f i
  · intro
    have : IsProper (p ≫ g) := by rw [h]; infer_instance
    have := IsSeparated.of_comp_surjective p g
    exact IsProper.of_comp_surjective p g

/-- For `f : X ⟶ Y` proper and `q : Z ⟶ S` separated, the morphism
`pullback.lift f g hg : X ⟶ Y ×_S Z` is proper. -/
theorem IsProper.pullback_lift {X Y Z S : Scheme.{u}} {f : X ⟶ Y} {g : X ⟶ Z} {p : Y ⟶ S}
    {q : Z ⟶ S} [IsProper f] [IsSeparated q] (hg : f ≫ p = g ≫ q) :
    IsProper (pullback.lift f g hg) := by
  have : IsProper (pullback.lift f g hg ≫ pullback.fst p q) := by simpa
  exact .of_comp _ (pullback.fst p q)

/-- A morphism of affine schemes `Spec S ⟶ Spec R` is proper if and only if the ring map
`R → S` is finite. -/
@[simp]
lemma IsProper.SpecMap_iff {R S : CommRingCat.{u}} (f : R ⟶ S) :
    IsProper (Spec.map f) ↔ f.hom.Finite := by
  rw [← IsFinite.SpecMap_iff, IsFinite.iff_isProper_and_isAffineHom,
    and_iff_left (by infer_instance)]

/-- A preconnected scheme that is affine and universally closed over a field has at most one
point. -/
theorem Scheme.Hom.subsingleton_of_isAffine_of_universallyClosed {K : Type u} [Field K]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) [PreconnectedSpace X] [IsAffine X]
    [UniversallyClosed f] : Subsingleton X := by
  -- The ring of global functions `Γ(X, ⊤)` is integral over `K`.
  let F := (Scheme.ΓSpecIso _).inv ≫ f.appTop
  have : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed f
  algebraize [F.hom]
  -- Two points of `X ≅ Spec Γ(X, ⊤)` are equal when they define the same prime ideal, so it is
  -- enough to show that each global function `r` lies in both primes or in neither.
  let g : X → PrimeSpectrum Γ(X, ⊤) := X.isoSpec.hom
  refine ⟨fun x y ↦ X.isoSpec.hom.isOpenEmbedding.injective
    (PrimeSpectrum.ext (Ideal.ext fun r ↦ ?_))⟩
  -- The subalgebra `K[r]` is finite-dimensional, hence Artinian, so its spectrum is discrete and
  -- the induced continuous map from the preconnected space `X` to it is constant.
  let A := Algebra.adjoin K {r}
  have : Module.Finite K A :=
    Algebra.finite_adjoin_simple_of_isIntegral (Algebra.IsIntegral.isIntegral r)
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  let h : X → PrimeSpectrum A := PrimeSpectrum.comap (algebraMap A Γ(X, ⊤)) ∘ g
  have hxy : h x = h y :=
    ((PrimeSpectrum.continuous_comap _).comp X.isoSpec.hom.continuous).isConst_of_preconnectedSpace
      x y
  -- The function `r` lies in the prime of a point exactly when `r ∈ K[r]` lies in its image.
  have key (z : X) :
      r ∈ (g z).asIdeal ↔ (⟨r, Algebra.self_mem_adjoin_singleton K r⟩ : A) ∈ (h z).asIdeal := by
    simp [h, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  exact (key x).trans (hxy ▸ (key y).symm)

/-- In a preconnected scheme with more than one point that is universally closed over a field, no
affine open is the whole scheme. -/
theorem IsAffineOpen.ne_top_of_universallyClosed {K : Type u} [Field K] {X : Scheme.{u}}
    {U : X.Opens} (hU : IsAffineOpen U) (f : X ⟶ Spec (.of K)) [PreconnectedSpace X]
    [UniversallyClosed f] [Nontrivial X] : U ≠ ⊤ := by
  rintro rfl
  have : IsAffine X := hU.isAffine_of_range_subset (𝟙 X) (by simp)
  exact not_subsingleton X f.subsingleton_of_isAffine_of_universallyClosed

/-- In a scheme universally closed over a field, a preconnected closed subset contained in an affine
open has at most one point. -/
theorem IsAffineOpen.subsingleton_of_isPreconnected_of_subset {K : Type u} [Field K]
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (f : X ⟶ Spec (.of K))
    [UniversallyClosed f] {Z : Set X} (hZ : IsClosed Z) (hconn : _root_.IsPreconnected Z)
    (hZU : Z ⊆ U) : Z.Subsingleton := by
  -- The closed subscheme with support `Z` is affine and universally closed over `K`.
  let ι := (Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩).subschemeι
  have hrange : Set.range ι = Z := by simp [ι]
  have := hU.isAffine_of_range_subset ι (hrange.trans_subset hZU)
  have : PreconnectedSpace _ := ⟨ι.isClosedEmbedding.isInducing.isPreconnected_image.mp <| by
    rwa [Set.image_univ, hrange]⟩
  have := (ι ≫ f).subsingleton_of_isAffine_of_universallyClosed
  exact hrange ▸ Set.subsingleton_range ι

/-- In a scheme universally closed over a field, a closed subset contained in an affine open has
Krull dimension at most zero. For instance, a closed subset of a projective space over a field that
misses a hypersurface has dimension at most zero, so it is finite, projective space being
Noetherian. -/
theorem IsAffineOpen.topologicalKrullDim_le_zero_of_subset {K : Type u} [Field K]
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (f : X ⟶ Spec (.of K))
    [UniversallyClosed f] {Z : Set X} (hZ : IsClosed Z) (hZU : Z ⊆ U) :
    topologicalKrullDim Z ≤ 0 := by
  -- The closed subscheme `Y` with support `Z` maps into the affine open `U` by an affine morphism,
  -- so it is affine; it is universally closed over `K`, so `Γ(Y, ⊤)` is integral over `K` and has
  -- Krull dimension zero.
  let I := Scheme.IdealSheafData.vanishingIdeal ⟨Z, hZ⟩
  let Y := I.subscheme
  let ι : Y ⟶ X := I.subschemeι
  have hrange : Set.range ι = Z := by simp [ι, Y, I]
  have : IsAffine Y := hU.isAffine_of_range_subset ι (hrange.trans_subset hZU)
  let F := (Scheme.ΓSpecIso _).inv ≫ (ι ≫ f).appTop
  have : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2
      (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed (ι ≫ f)
  algebraize [F.hom]
  calc topologicalKrullDim Z = topologicalKrullDim Y :=
        ((ι.isClosedEmbedding.isEmbedding.toHomeomorph).trans
          (Homeomorph.setCongr hrange)).isHomeomorph.topologicalKrullDim_eq.symm
    _ = ringKrullDim Γ(Y, ⊤) :=
        -- The underlying space of `Spec R` is `PrimeSpectrum R` by definition.
        (Y.isoSpec.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq).trans
          (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _)
    _ ≤ ringKrullDim K := TauCeti.ringKrullDim_le_of_isIntegral
    _ = 0 := ringKrullDim_eq_zero_of_field K

/-- For a universally closed morphism `f : X ⟶ Y` and an affine open `U ⊆ Y`, the ring map
`Γ(Y, U) ⟶ Γ(X, f⁻¹U)` is integral. This is Mathlib's `isIntegral_appTop_of_universallyClosed`
for the restriction of `f` over `U`. -/
theorem Scheme.Hom.isIntegral_app_of_universallyClosed {X Y : Scheme.{u}} (f : X ⟶ Y)
    [UniversallyClosed f] {U : Y.Opens} (hU : IsAffineOpen U) : (f.app U).hom.IsIntegral := by
  have : IsAffine U := hU
  have h := isIntegral_appTop_of_universallyClosed (f ∣_ U)
  rw [morphismRestrict_appTop] at h
  replace h := (RingHom.isIntegral_respectsIso.cancel_right_isIso _ _).mp h
  -- Transport along `U.ι ''ᵁ ⊤ = U`, which changes the type of `f.app`.
  have key : ∀ W, W = U → (f.app W).hom.IsIntegral → (f.app U).hom.IsIntegral := by
    rintro _ rfl h
    exact h
  exact key _ (by simp) h

/-- An open subscheme whose inclusion is closed is proper over any base over which the ambient
scheme is proper. -/
instance Scheme.Opens.isProper_over {S X : Scheme} [X.Over S] (U : X.Opens)
    [IsClosedImmersion U.ι] [IsProper (X ↘ S)] : IsProper (U.toScheme ↘ S) := by
  rw [← Scheme.Opens.ι_comp_over]
  infer_instance

/-- A scheme with a proper morphism over `S` to a scheme proper over `S` is proper over `S`. -/
theorem Scheme.Hom.isProper_over {X Y : Scheme} (S : Scheme) [X.Over S] [Y.Over S] (f : X ⟶ Y)
    [f.IsOver S] [IsProper f] [IsProper (Y ↘ S)] : IsProper (X ↘ S) := by
  rw [← comp_over f S]
  infer_instance

/-- A morphism over `S` from a scheme proper over `S` to a scheme separated over `S` is proper. -/
theorem Scheme.Hom.isProper_of_isOver {X Y : Scheme} (S : Scheme) [X.Over S] [Y.Over S]
    (f : X ⟶ Y) [f.IsOver S] [IsProper (X ↘ S)] [IsSeparated (Y ↘ S)] : IsProper f := by
  have : IsProper (f ≫ Y ↘ S) := by rw [comp_over]; infer_instance
  exact .of_comp f (Y ↘ S)

/-- A morphism from a proper object to a separated object of the slice over `S` is proper
as a morphism of schemes. -/
theorem _root_.CategoryTheory.Over.Hom.isProper_left {S : Scheme.{u}} {X Y : Over S}
    [IsProper X.hom] [IsSeparated Y.hom] (f : X ⟶ Y) : IsProper f.left := by
  have : IsProper (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  exact .of_comp _ Y.hom

/-- A monomorphism from a proper object to a separated object of the slice over `S` is a closed
immersion of schemes. -/
theorem _root_.CategoryTheory.Over.Hom.isClosedImmersion_left {S : Scheme.{u}} {X Y : Over S}
    [IsProper X.hom] [IsSeparated Y.hom] (f : X ⟶ Y) [Mono f] : IsClosedImmersion f.left :=
  (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨f.isProper_left, inferInstance⟩

end AlgebraicGeometry
