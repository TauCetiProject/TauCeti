/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Finite

/-!
# Closed immersions to projective space defined by sections

Let `X` be a scheme with sections `s i` of a line bundle `L` without common zero, and let
`L.projectiveMap s c hcover : X ⟶ Proj R[X_i]` be the morphism they define, with coefficients
`c : R →+* Γ(X, ⊤)`. If it is a closed immersion, every chart `L.coordinateRingHom s c i` is
surjective: the functions on the nonvanishing locus of `s i` are polynomials in the section ratios
`s j / s i` with coefficients from `R`. This is the converse of
`TauCeti.AlgebraicGeometry.InvertibleSheaf.isClosedImmersion_projectiveMap_resLE`. The proof pulls
back functions on the affine chart `D₊(X_i)` along the closed immersion, through the factorization
`TauCeti.AlgebraicGeometry.InvertibleSheaf.exists_surjective_coordinateRingHom_eq_comp` of the chart
homomorphism.

When `X` is proper over `Spec R` and the projective map, with the coefficients of the structure
morphism, is a monomorphism, it is a closed immersion. This is the case of
`TauCeti.AlgebraicGeometry.InvertibleSheaf.isClosedImmersion_projectiveMap` in which the
coefficients come from a given morphism to `Spec R`.

## Main results

* `TauCeti.AlgebraicGeometry.InvertibleSheaf.surjective_coordinateRingHom_of_isClosedImmersion`:
  charts of a closed immersion to projective space are polynomial in the section ratios.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.isClosedImmersion_projectiveMap_appTop`: for `X`
  proper over `Spec R`, a monomorphism to projective space with the coefficients of the structure
  morphism is a closed immersion.

Surjectivity of the charts is the input to Serre's theorem on finite generation, used to show that
sections of high tensor powers are spanned by forms in the coordinates.

## References

* R. Hartshorne, *Algebraic Geometry*, Chapter II, Proposition 7.2.

## Provenance

In https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean) the surjectivity of the charts is
`New.LineBundle.IsProjEmbedding.exists_affine_chart` in
`src/Lib/General/Geometry/ProjectiveSpace.lean`, used by
`New.Variety.exists_mul_pow_mem_formSpan_of_isSection` in
`src/Lib/General/Geometry/SerreTheorem.lean`.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} (L : InvertibleSheaf X) {I R : Type u} [CommRing R]
  (s : I → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))
  (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

/-- **Charts of a closed immersion to projective space are polynomial.** If the morphism to
projective space defined by the sections `s i` is a closed immersion, the functions on each
nonvanishing locus of an `s i` are polynomials in the section ratios with coefficients from `R`. -/
theorem surjective_coordinateRingHom_of_isClosedImmersion
    [IsClosedImmersion (L.projectiveMap s c hcover)] (i : I) :
    Function.Surjective (L.coordinateRingHom s c i) := by
  let A := MvPolynomial.homogeneousSubmodule I R
  let D := Proj.basicOpen A (MvPolynomial.X i)
  have hX : MvPolynomial.X i ∈ A 1 := MvPolynomial.X_mem_homogeneousSubmodule i
  -- pulling back functions on the affine chart `D` onto its preimage is surjective
  have happ : Function.Surjective ((L.projectiveMap s c hcover).appLE D
      (L.obj.nonvanishingLocus (s i)) (L.projectiveMap_preimage_basicOpen s c hcover i).ge) := by
    refine ((L.projectiveMap s c hcover).appLE_congr le_rfl rfl
      (L.projectiveMap_preimage_basicOpen s c hcover i) fun f ↦ Function.Surjective f).1 ?_
    rw [Scheme.Hom.appLE_eq_app]
    exact (L.projectiveMap s c hcover).app_surjective D
      (Proj.isAffineOpen_basicOpen A _ hX one_pos)
  -- the chart homomorphism is this pull-back between a surjection and an isomorphism
  obtain ⟨σ, hσ, h⟩ := L.exists_surjective_coordinateRingHom_eq_comp s c hcover i
  rw [h]
  exact ((ConcreteCategory.bijective_of_isIso
    (L.obj.nonvanishingLocus (s i)).topIso.inv).surjective.comp happ).comp hσ

/-- **Proper monomorphisms to projective space are closed immersions.** If `X` is proper over
`Spec R` and the morphism to projective space defined by the sections `s i`, with the coefficient
map of the structure morphism, is a monomorphism, it is a closed immersion. -/
theorem isClosedImmersion_projectiveMap_appTop (f : X ⟶ Spec (.of R)) [IsProper f]
    [Mono (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hcover)] :
    IsClosedImmersion
      (L.projectiveMap s ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom hcover) := by
  have := L.isProper_projectiveMap_appTop s hcover f
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨inferInstance, inferInstance⟩

end TauCeti.AlgebraicGeometry.InvertibleSheaf
