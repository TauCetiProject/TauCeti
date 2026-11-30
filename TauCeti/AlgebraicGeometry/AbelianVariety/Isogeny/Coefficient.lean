/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.Algebra.Algebra.NatCast

/-!
# Inverting isogenies of abelian varieties with coefficients

An isogeny of abelian varieties becomes an isomorphism with coefficients in any commutative
ring in which its rank at the target identity is a unit. In particular, every isogeny becomes
an isomorphism with rational coefficients.
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u v

variable {K : Type u} [Field K] {A B : AbelianVariety K}

open scoped Hom

/-- An isogeny becomes invertible with coefficients in `R` if its rank is a unit in `R`. -/
theorem IsIsogeny.isIso_coefficientFunctor_map_of_isUnit_finrank (R : Type v) [CommRing R]
    {f : A ⟶ B} (hf : IsIsogeny f)
    (hu : IsUnit ((Hom.toSchemeHom f).finrank B.zeroPoint : R)) :
    IsIso ((coefficientFunctor R).map f) := by
  obtain ⟨g, hA, hB⟩ := hf.exists_comp_eq_mulBy_finrank
  exact isIso_coefficientFunctor_map_of_isUnit_of_comp_eq_mulBy_of_comp_eq_mulBy R
    (n := ((Hom.toSchemeHom f).finrank B.zeroPoint : ℤ)) (by simpa only [Int.cast_natCast] using hu)
    hA hB

/-- Every isogeny becomes an isomorphism with coefficients in a commutative `ℚ`-algebra. -/
theorem IsIsogeny.isIso_coefficientFunctor_map (R : Type v) [CommRing R] [Algebra ℚ R]
    {f : A ⟶ B} (hf : IsIsogeny f) : IsIso ((coefficientFunctor R).map f) := by
  let F := Hom.toSchemeHom f
  have := hf.isFinite
  have := hf.flat
  have hpos : 0 < F.finrank B.zeroPoint :=
    F.one_le_finrank_iff_surjective.mpr hf.surjective B.zeroPoint
  exact hf.isIso_coefficientFunctor_map_of_isUnit_finrank R (isUnit_natCast_of_ne_zero ℚ hpos.ne')

/-- Every isogeny becomes an isomorphism in the rational coefficient category. -/
theorem IsIsogeny.isIso_rational_coefficientFunctor_map {f : A ⟶ B} (hf : IsIsogeny f) :
    IsIso ((coefficientFunctor ℚ).map f) :=
  hf.isIso_coefficientFunctor_map ℚ

/-- An endomorphism that is an isogeny maps to a unit of the scalar-extended endomorphism
algebra if its rank is a unit in the coefficient ring. -/
theorem IsIsogeny.isUnit_includeRight_of_isUnit_finrank (R : Type v) [CommRing R]
    {f : A ⟶ A} (hf : IsIsogeny f)
    (hu : IsUnit ((Hom.toSchemeHom f).finrank A.zeroPoint : R)) :
    IsUnit ((Algebra.TensorProduct.includeRight : End A →ₐ[ℤ] R ⊗[ℤ] End A) (End.ofHom f)) :=
  (isUnit_includeRight_iff_isIso_coefficientFunctor_map R).mpr
    (hf.isIso_coefficientFunctor_map_of_isUnit_finrank R hu)

/-- An endomorphism that is an isogeny maps to a unit of the endomorphism algebra with
coefficients in a commutative `ℚ`-algebra. -/
theorem IsIsogeny.isUnit_includeRight (R : Type v) [CommRing R] [Algebra ℚ R]
    {f : A ⟶ A} (hf : IsIsogeny f) :
    IsUnit ((Algebra.TensorProduct.includeRight : End A →ₐ[ℤ] R ⊗[ℤ] End A) (End.ofHom f)) :=
  (isUnit_includeRight_iff_isIso_coefficientFunctor_map R).mpr (hf.isIso_coefficientFunctor_map R)

/-- An endomorphism that is an isogeny maps to a unit of the rational endomorphism algebra. -/
theorem IsIsogeny.isUnit_includeRight_end0 {f : A ⟶ A} (hf : IsIsogeny f) :
    IsUnit ((Algebra.TensorProduct.includeRight : End A →ₐ[ℤ] End0 A) (End.ofHom f)) :=
  hf.isUnit_includeRight ℚ

end TauCeti.AlgebraicGeometry.AbelianVariety
