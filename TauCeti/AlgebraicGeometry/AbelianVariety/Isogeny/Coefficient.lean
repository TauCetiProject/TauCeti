/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse

/-!
# Inverting isogenies of abelian varieties with coefficients

An isogeny of abelian varieties becomes an isomorphism with coefficients in any commutative
ring in which its rank at the target identity is a unit. In particular, every isogeny becomes
an isomorphism with rational coefficients.
-/

public section

open CategoryTheory AlgebraicGeometry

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

/-- Every isogeny becomes an isomorphism in the rational coefficient category. -/
theorem IsIsogeny.isIso_rational_coefficientFunctor_map {f : A ⟶ B} (hf : IsIsogeny f) :
    IsIso ((coefficientFunctor ℚ).map f) := by
  let F := Hom.toSchemeHom f
  have := hf.isFinite
  have := hf.flat
  have hpos : 0 < F.finrank B.zeroPoint :=
    F.one_le_finrank_iff_surjective.mpr hf.surjective B.zeroPoint
  exact hf.isIso_coefficientFunctor_map_of_isUnit_finrank ℚ
    (isUnit_iff_ne_zero.mpr (by exact_mod_cast hpos.ne'))

/-- An endomorphism that is an isogeny maps to a unit of the rational endomorphism algebra. -/
theorem IsIsogeny.isUnit_includeRight_end0 {f : A ⟶ A} (hf : IsIsogeny f) :
    IsUnit ((Algebra.TensorProduct.includeRight : End A →ₐ[ℤ] End0 A) (End.ofHom f)) := by
  let X : WithCoefficients ℚ K := ⟨A⟩
  let fQ := (coefficientFunctor ℚ).map f
  let g : X ⟶ X := (WithCoefficients.homLinearEquiv X X).symm (CoefficientHom.ofHom ℚ f)
  let e : (coefficientFunctor ℚ).obj A ≅ X := eqToIso (coefficientFunctor_obj ℚ A)
  have hi : IsIso fQ := hf.isIso_rational_coefficientFunctor_map
  have hg : g = e.inv ≫ fQ ≫ e.hom :=
    (eqToHom_coefficientFunctor_map_eq ℚ f).symm
  have hu : IsUnit (CategoryTheory.End.of g) := by
    apply (CategoryTheory.isUnit_iff_isIso _).mpr
    rw [hg]
    infer_instance
  simpa only [WithCoefficients.endAlgEquiv_apply, g, LinearEquiv.apply_symm_apply,
    CoefficientHom.endEquiv_ofHom] using hu.map (WithCoefficients.endAlgEquiv X)

end TauCeti.AlgebraicGeometry.AbelianVariety
