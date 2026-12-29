/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Equivariant
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
public import TauCeti.CategoryTheory.Linear.Conj
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Image


/-!
# Inverting isogenies of abelian varieties with coefficients

An isogeny of abelian varieties becomes an isomorphism with coefficients in any commutative
ring in which its rank at the target identity is a unit. A homomorphism that is invertible with
coefficients in `R` (`AbelianVariety.coefficientIso`) identifies the endomorphism algebras with
coefficients in `R` (`AbelianVariety.coefficientEndAlgEquiv`): the image of `α` is the
endomorphism `β` of the target with `α ≫ f = f ≫ β`
(`AbelianVariety.intertwines_coefficientEndAlgEquiv`). Every isogeny becomes an isomorphism with
rational coefficients, so an isogeny identifies the rational endomorphism algebras
(`AbelianVariety.IsIsogeny.end0AlgEquiv`, `AbelianVariety.IsIsogeny.intertwines_end0AlgEquiv`).

Multiplication by a nonzero integer on a positive-dimensional abelian variety is an isogeny, hence
nonzero, so the rational endomorphism algebra `End0 A` of such an abelian variety is nontrivial
(`AbelianVariety.nontrivial_end0`). Conversely, the rational endomorphism algebra of an abelian
variety of dimension zero is zero (`AbelianVariety.subsingleton_end0_of_dim_eq_zero`).

A retract `B` of `A` with coefficients in a localization of `ℤ` at a submonoid `S` has integral
homomorphisms `f : B ⟶ A` and `r : A ⟶ B` with `f ≫ r = [n]` for some `n ∈ S`
(`AbelianVariety.nonempty_retract_coefficientFunctor_iff_of_isLocalization`). When `[n]` on `B`
is an isogeny for every `n ∈ S`, `f` is then an isogeny onto its image, so `B` is isogenous to an
abelian subvariety of `A`
(`AbelianVariety.exists_isIsogeny_isClosedImmersion_of_retract_of_isLocalization`). Every nonzero
`[n]` is an isogeny, in every characteristic, so this applies whenever `0 ∉ S`; in particular a
retract with rational coefficients is isogenous to an abelian subvariety
(`CategoryTheory.Retract.exists_isIsogeny_isClosedImmersion`).
-/

public section

open CategoryTheory AlgebraicGeometry TensorProduct

open scoped nonZeroDivisors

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

/-- A homomorphism that becomes invertible with coefficients in `R`, as an isomorphism
`⟨A⟩ ≅ ⟨B⟩` of the coefficient category `WithCoefficients R K`. Its underlying coefficient
homomorphism is `CoefficientHom.ofHom R f` (`AbelianVariety.homLinearEquiv_coefficientIso_hom`). -/
noncomputable def coefficientIso (R : Type v) [CommRing R] (f : A ⟶ B)
    [IsIso ((coefficientFunctor R).map f)] : (⟨A⟩ : WithCoefficients R K) ≅ ⟨B⟩ :=
  eqToIso (coefficientFunctor_obj R A).symm ≪≫ asIso ((coefficientFunctor R).map f) ≪≫
    eqToIso (coefficientFunctor_obj R B)

/-- The isomorphism `AbelianVariety.coefficientIso R f` is the coefficient homomorphism of `f`. -/
@[simp]
lemma homLinearEquiv_coefficientIso_hom (R : Type v) [CommRing R] (f : A ⟶ B)
    [IsIso ((coefficientFunctor R).map f)] :
    WithCoefficients.homLinearEquiv _ _ (coefficientIso R f).hom = CoefficientHom.ofHom R f := by
  simp only [coefficientIso, Iso.trans_hom, eqToIso.hom, asIso_hom,
    eqToHom_coefficientFunctor_map_eq, LinearEquiv.apply_symm_apply]

/-- A homomorphism `f` that becomes invertible with coefficients in `R` identifies the
endomorphism algebras with coefficients in `R`, by conjugation with
`AbelianVariety.coefficientIso R f`. -/
noncomputable def coefficientEndAlgEquiv (R : Type v) [CommRing R] (f : A ⟶ B)
    [IsIso ((coefficientFunctor R).map f)] : R ⊗[ℤ] End A ≃ₐ[R] R ⊗[ℤ] End B :=
  (WithCoefficients.endAlgEquiv ⟨A⟩).symm.trans
    (((coefficientIso R f).conjAlgEquiv R).trans (WithCoefficients.endAlgEquiv ⟨B⟩))

/-- `AbelianVariety.coefficientEndAlgEquiv R f` is conjugation by
`AbelianVariety.coefficientIso R f` on endomorphisms of the coefficient category. -/
lemma coefficientEndAlgEquiv_endAlgEquiv (R : Type v) [CommRing R] (f : A ⟶ B)
    [IsIso ((coefficientFunctor R).map f)] (x : CategoryTheory.End (⟨A⟩ : WithCoefficients R K)) :
    coefficientEndAlgEquiv R f (WithCoefficients.endAlgEquiv ⟨A⟩ x) =
      WithCoefficients.endAlgEquiv ⟨B⟩ ((coefficientIso R f).conjAlgEquiv R x) := by
  simp only [coefficientEndAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]

/-- A homomorphism `f` that is invertible with coefficients in `R` intertwines each
endomorphism `α` of its source with its image under `AbelianVariety.coefficientEndAlgEquiv`:
`α ≫ f = f ≫ coefficientEndAlgEquiv R f α` with coefficients in `R`. Since `f` is invertible
with these coefficients, this characterises `coefficientEndAlgEquiv R f α`. -/
theorem intertwines_coefficientEndAlgEquiv (R : Type v) [CommRing R] (f : A ⟶ B)
    [IsIso ((coefficientFunctor R).map f)] (α : R ⊗[ℤ] End A) :
    CoefficientHom.Intertwines (CoefficientHom.ofHom R f) α (coefficientEndAlgEquiv R f α) := by
  obtain ⟨x, rfl⟩ := (WithCoefficients.endAlgEquiv ⟨A⟩).surjective α
  -- The key step, with `e = coefficientIso R f`: `x ≫ e.hom = e.hom ≫ (e.inv ≫ x ≫ e.hom)`.
  have key : x.asHom ≫ (coefficientIso R f).hom =
      (coefficientIso R f).hom ≫ ((coefficientIso R f).conjAlgEquiv R x).asHom := by
    rw [Iso.conjAlgEquiv_apply, Iso.conj_apply_asHom, Iso.hom_inv_id_assoc]
  rw [CoefficientHom.intertwines_iff, coefficientEndAlgEquiv_endAlgEquiv]
  -- Composition in `WithCoefficients R K` is `CoefficientHom.comp` (`homLinearEquiv_comp`).
  simpa only [WithCoefficients.homLinearEquiv_comp (A := ⟨A⟩) (C := ⟨B⟩),
    homLinearEquiv_coefficientIso_hom R f, WithCoefficients.endAlgEquiv_apply ⟨A⟩,
    WithCoefficients.endAlgEquiv_apply ⟨B⟩, LinearEquiv.symm_apply_apply] using
    congrArg (WithCoefficients.homLinearEquiv _ _) key

/-- **An isogeny identifies the rational endomorphism algebras**: it becomes an isomorphism with
rational coefficients, and conjugation by that isomorphism is an algebra equivalence
(`AbelianVariety.coefficientEndAlgEquiv`). -/
noncomputable def IsIsogeny.end0AlgEquiv {f : A ⟶ B} (hf : IsIsogeny f) :
    End0 A ≃ₐ[ℚ] End0 B :=
  have := hf.isIso_coefficientFunctor_map ℚ
  coefficientEndAlgEquiv ℚ f

/-- An isogeny `f` intertwines each rational endomorphism `α` of its source with its image under
`AbelianVariety.IsIsogeny.end0AlgEquiv`: `α ≫ f = f ≫ hf.end0AlgEquiv α` with rational
coefficients. Since `f` is invertible with rational coefficients, this characterises
`hf.end0AlgEquiv α`. -/
theorem IsIsogeny.intertwines_end0AlgEquiv {f : A ⟶ B} (hf : IsIsogeny f) (α : End0 A) :
    CoefficientHom.Intertwines (CoefficientHom.ofHom ℚ f) α (hf.end0AlgEquiv α) :=
  have := hf.isIso_coefficientFunctor_map ℚ
  intertwines_coefficientEndAlgEquiv ℚ f α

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

/-- The rational endomorphism algebra of an abelian variety of nonzero dimension is nontrivial: no
nonzero integer multiple of the identity is the zero homomorphism. -/
theorem nontrivial_end0 (hA : A.dim ≠ 0) : Nontrivial (End0 A) := by
  refine ⟨1, 0, fun h ↦ ?_⟩
  have h' : CoefficientHom.ofHom ℚ (𝟙 A) = CoefficientHom.ofHom ℚ (1 : A ⟶ A) := by
    apply (CoefficientHom.endEquiv ℚ A).injective
    rw [CoefficientHom.ofHom_id, CoefficientHom.endEquiv_id, h, CoefficientHom.ofHom_one,
      map_zero]
  obtain ⟨n, hn, hpow⟩ := CoefficientHom.ofHom_eq_ofHom_iff.mp h'
  rw [one_zpow, ← mulBy_eq_zpow] at hpow
  exact mulBy_ne_one hA hn hpow

/-- The rational endomorphism algebra of an abelian variety of dimension zero is zero. -/
theorem subsingleton_end0_of_dim_eq_zero (hA : A.dim = 0) : Subsingleton (End0 A) := by
  have : Subsingleton (End A) :=
    ⟨fun x y ↦ End.toHom_injective (((isZero_iff_dim_eq_zero A).mpr hA).eq_of_src _ _)⟩
  infer_instance

/-- Let `R` be the localization of `ℤ` at a submonoid `S` such that multiplication by `n` on `B`
is an isogeny for every `n ∈ S` (for instance, when `0 ∉ S`, by `isIsogeny_mulBy`). A retract `B`
of `A` in the category of abelian varieties with coefficients in `R` is isogenous to an abelian
subvariety of `A`: there are an abelian subvariety `i : B' ⟶ A` and an isogeny `B ⟶ B'`. -/
theorem exists_isIsogeny_isClosedImmersion_of_retract_of_isLocalization (R : Type*) [CommRing R]
    [Algebra ℤ R] (S : Submonoid ℤ) [IsLocalization S R] (hS : ∀ n ∈ S, IsIsogeny (mulBy B n))
    (ρ : Retract ((coefficientFunctor R).obj B) ((coefficientFunctor R).obj A)) :
    ∃ (B' : AbelianVariety K) (u : B ⟶ B') (i : B' ⟶ A),
      IsIsogeny u ∧ IsClosedImmersion (Hom.toSchemeHom i) := by
  obtain ⟨n, f, r, h⟩ :=
    (nonempty_retract_coefficientFunctor_iff_of_isLocalization R S A B).mp ⟨ρ⟩
  have hiso : IsIsogeny (f ≫ r) := h ▸ hS n n.property
  exact ⟨image f, toImage f, imageι f, isIsogeny_toImage_of_isIsogeny_comp f r hiso, inferInstance⟩

end TauCeti.AlgebraicGeometry.AbelianVariety

namespace CategoryTheory.Retract

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- A retract `B` of `A` in the category of abelian varieties with rational homomorphisms is
isogenous to an abelian subvariety of `A`, in every characteristic of `K`: there are an abelian
subvariety `i : B' ⟶ A` and an isogeny `B ⟶ B'`. -/
theorem exists_isIsogeny_isClosedImmersion
    (ρ : Retract ((coefficientFunctor ℚ).obj B) ((coefficientFunctor ℚ).obj A)) :
    ∃ (B' : AbelianVariety K) (u : B ⟶ B') (i : B' ⟶ A),
      IsIsogeny u ∧ IsClosedImmersion (Hom.toSchemeHom i) :=
  exists_isIsogeny_isClosedImmersion_of_retract_of_isLocalization ℚ ℤ⁰
    (fun _ hn ↦ isIsogeny_mulBy B (nonZeroDivisors.ne_zero hn)) ρ

end CategoryTheory.Retract
