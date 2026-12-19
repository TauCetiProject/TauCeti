/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion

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
(`AlgebraicGeometry.IsAffineOpen.ne_top_of_universallyClosed`).

A preimmersion `f : X ⟶ Y` into a separated scheme over `S` is a closed immersion when the
composite `X ⟶ S` is universally closed
(`AlgebraicGeometry.IsClosedImmersion.of_comp_of_isSeparated`).

A separated, locally finite type morphism is proper if its composite with a surjective
morphism on the source is universally closed
(`AlgebraicGeometry.IsProper.of_comp_surjective`). For `f : X ⟶ Y` proper and `Z` separated over
`S`, the morphism `pullback.lift f g hg : X ⟶ Y ×_S Z`, such as the graph of `g : X ⟶ Z`, is proper
(`AlgebraicGeometry.IsProper.pullback_lift`).

For a universally closed morphism `f : X ⟶ Y` and an affine open `U ⊆ Y`, the ring map
`Γ(Y, U) ⟶ Γ(X, f⁻¹U)` is integral
(`AlgebraicGeometry.Scheme.Hom.isIntegral_app_of_universallyClosed`). This is Mathlib's
`AlgebraicGeometry.isIntegral_appTop_of_universallyClosed` applied to the restriction of `f`
over `U`; it holds without finiteness or Noetherian hypotheses.

An open subscheme whose inclusion is a closed immersion is proper over every base over which
the ambient scheme is proper (`AlgebraicGeometry.Scheme.Opens.isProper_over`). More generally,
a scheme with a proper morphism over `S` to a scheme proper over `S` is proper over `S`
(`AlgebraicGeometry.Scheme.Hom.isProper_over`). A morphism over `S` from a scheme proper over `S`
to one separated over `S` is proper (`AlgebraicGeometry.Scheme.Hom.isProper_of_isOver`).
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
  -- `IsAffineOpen ⊤` is by definition `IsAffine ↑⊤`.
  have : IsAffine (⊤ : X.Opens) := hU
  have : IsAffine X := IsAffine.of_isIso X.topIso.inv
  exact not_subsingleton X f.subsingleton_of_isAffine_of_universallyClosed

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

end AlgebraicGeometry
