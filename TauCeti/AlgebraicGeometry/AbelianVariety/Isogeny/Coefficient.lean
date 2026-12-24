/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Equivariant
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace
import TauCeti.CategoryTheory.Linear.Conj

/-!
# Inverting isogenies of abelian varieties with coefficients

An isogeny of abelian varieties becomes an isomorphism with coefficients in any commutative
ring in which its rank at the target identity is a unit. In particular, every isogeny becomes
an isomorphism with rational coefficients, so an isogeny identifies the rational endomorphism
algebras (`AbelianVariety.IsIsogeny.end0AlgEquiv`): the image of `α` is the rational
endomorphism `β` of the target with `α ≫ f = f ≫ β`
(`AbelianVariety.IsIsogeny.intertwines_end0AlgEquiv`).

In characteristic zero, multiplication by a nonzero integer on a positive-dimensional abelian
variety is an isogeny, hence nonzero, so the rational endomorphism algebra `End0 A` of such an
abelian variety is nontrivial (`AbelianVariety.nontrivial_end0`).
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
  obtain ⟨g, hA, hB⟩ := hf.exists_comp_eq_mulBy_deg
  rw [deg_eq_finrank hf B.zeroPoint] at hA hB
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

/-- **An isogeny identifies the rational endomorphism algebras**: it becomes an isomorphism with
rational coefficients, and conjugation by that isomorphism is an algebra equivalence. -/
noncomputable def IsIsogeny.end0AlgEquiv {f : A ⟶ B} (hf : IsIsogeny f) :
    End0 A ≃ₐ[ℚ] End0 B :=
  have := hf.isIso_coefficientFunctor_map ℚ
  (WithCoefficients.endAlgEquiv ⟨A⟩).symm.trans
    (((eqToIso (coefficientFunctor_obj ℚ A).symm ≪≫ asIso ((coefficientFunctor ℚ).map f) ≪≫
      eqToIso (coefficientFunctor_obj ℚ B)).conjAlgEquiv ℚ).trans
        (WithCoefficients.endAlgEquiv ⟨B⟩))

/-- An isogeny `f` intertwines each rational endomorphism `α` of its source with its image under
`AbelianVariety.IsIsogeny.end0AlgEquiv`: `α ≫ f = f ≫ hf.end0AlgEquiv α` with rational
coefficients. Since `f` is invertible with rational coefficients, this characterises
`hf.end0AlgEquiv α`. -/
theorem IsIsogeny.intertwines_end0AlgEquiv {f : A ⟶ B} (hf : IsIsogeny f) (α : End0 A) :
    CoefficientHom.Intertwines (CoefficientHom.ofHom ℚ f) α (hf.end0AlgEquiv α) := by
  have := hf.isIso_coefficientFunctor_map ℚ
  let e : (⟨A⟩ : WithCoefficients ℚ K) ≅ ⟨B⟩ := eqToIso (coefficientFunctor_obj ℚ A).symm ≪≫
    asIso ((coefficientFunctor ℚ).map f) ≪≫ eqToIso (coefficientFunctor_obj ℚ B)
  have he : WithCoefficients.homLinearEquiv _ _ e.hom = CoefficientHom.ofHom ℚ f := by
    simp only [e, Iso.trans_hom, eqToIso.hom, asIso_hom, eqToHom_coefficientFunctor_map_eq,
      LinearEquiv.apply_symm_apply]
  obtain ⟨x, rfl⟩ := (WithCoefficients.endAlgEquiv ⟨A⟩).surjective α
  have hx : hf.end0AlgEquiv (WithCoefficients.endAlgEquiv ⟨A⟩ x) =
      WithCoefficients.endAlgEquiv ⟨B⟩ (e.conjAlgEquiv ℚ x) := by
    simp only [end0AlgEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
    rfl
  rw [CoefficientHom.intertwines_iff, hx, WithCoefficients.endAlgEquiv_apply,
    WithCoefficients.endAlgEquiv_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply, Iso.conjAlgEquiv_apply, Iso.conj_apply_asHom, ← he,
    ← WithCoefficients.homLinearEquiv_comp, ← WithCoefficients.homLinearEquiv_comp,
    Iso.hom_inv_id_assoc]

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

/-- In characteristic zero, the rational endomorphism algebra of an abelian variety of nonzero
dimension is nontrivial: no nonzero integer multiple of the identity is the zero homomorphism. -/
theorem nontrivial_end0 [CharZero K] (hA : A.dim ≠ 0) : Nontrivial (End0 A) := by
  refine ⟨1, 0, fun h ↦ ?_⟩
  have h' : CoefficientHom.ofHom ℚ (𝟙 A) = CoefficientHom.ofHom ℚ (1 : A ⟶ A) := by
    apply (CoefficientHom.endEquiv ℚ A).injective
    rw [CoefficientHom.ofHom_id, CoefficientHom.endEquiv_id, h, CoefficientHom.ofHom_one,
      map_zero]
  obtain ⟨n, hn, hpow⟩ := CoefficientHom.ofHom_eq_ofHom_iff.mp h'
  rw [one_zpow, ← mulBy_eq_zpow] at hpow
  exact mulBy_ne_one hA (Int.cast_ne_zero.mpr hn) hpow

end TauCeti.AlgebraicGeometry.AbelianVariety
