/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Criteria
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Image
import TauCeti.CategoryTheory.Linear.Basic

/-!
# Inverting isogenies of abelian varieties with coefficients

An isogeny of abelian varieties becomes an isomorphism with coefficients in any commutative
ring in which its rank at the target identity is a unit. In particular, every isogeny becomes
an isomorphism with rational coefficients. Conversely, a homomorphism that becomes an isomorphism
with rational coefficients is an isogeny
(`AbelianVariety.isIso_rat_coefficientFunctor_map_iff_isIsogeny`). More generally, a homomorphism
with rational coefficients is an isomorphism exactly when the integral homomorphism obtained by
clearing its denominators is an isogeny
(`AbelianVariety.WithCoefficients.isIso_iff_isIsogeny_of_zsmul_eq_ofHom`); for an element of
`End0 A` this characterizes the units (`AbelianVariety.isUnit_iff_isIsogeny_of_one_tmul_eq_zsmul`).
Therefore two abelian
varieties are isomorphic with rational coefficients exactly when there is an isogeny between them
(`AbelianVariety.WithCoefficients.nonempty_iso_iff_exists_isIsogeny`).

An isogeny `f : A ⟶ B` therefore identifies the rational endomorphism algebras
(`AbelianVariety.IsIsogeny.end0AlgEquiv`, the rational case of
`AbelianVariety.coefficientEndAlgEquiv`): the image of `α` is the rational endomorphism `β` of `B`
with `α ≫ f = f ≫ β` (`AbelianVariety.IsIsogeny.intertwines_iff_end0AlgEquiv_eq` in
`TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Equivariant`).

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

/-- An integral homomorphism becomes an isomorphism with rational coefficients exactly when it is
an isogeny. -/
theorem isIso_rat_coefficientFunctor_map_iff_isIsogeny (f : A ⟶ B) :
    IsIso ((coefficientFunctor ℚ).map f) ↔ IsIsogeny f := by
  refine ⟨fun h ↦ ?_, fun hf ↦ hf.isIso_coefficientFunctor_map ℚ⟩
  obtain ⟨n, g, hn, hA, hB⟩ := (isIso_rat_coefficientFunctor_map_iff f).mp h
  -- One of the two composites `f ≫ g = [n]` and `g ≫ f = [n]` passes through the smaller variety.
  rcases le_total B.dim A.dim with hdim | hdim
  · exact ((isIsogeny_comp_iff f g hdim).mp (by rw [hA]; exact isIsogeny_mulBy A hn)).1
  · exact ((isIsogeny_comp_iff g f hdim).mp (by rw [hB]; exact isIsogeny_mulBy B hn)).2

/-- A homomorphism `φ` with rational coefficients is an isomorphism exactly when the integral
homomorphism `f = n • φ`, for a nonzero integer `n`, is an isogeny. -/
theorem WithCoefficients.isIso_iff_isIsogeny_of_zsmul_eq_ofHom {X Y : WithCoefficients ℚ K}
    {φ : X ⟶ Y} {n : ℤ} (hn : n ≠ 0) {f : X.toAbelianVariety ⟶ Y.toAbelianVariety}
    (h : n • homLinearEquiv X Y φ = CoefficientHom.ofHom ℚ f) : IsIso φ ↔ IsIsogeny f := by
  -- With rational coefficients, `f` is the unit multiple `n • φ` of `φ`.
  have hφ : (homLinearEquiv X Y).symm (CoefficientHom.ofHom ℚ f) =
      Units.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn) • φ := by
    rw [LinearEquiv.symm_apply_eq, ← h, Units.smul_mk0, map_smul, Int.cast_smul_eq_zsmul]
  rw [← isIso_rat_coefficientFunctor_map_iff_isIsogeny, coefficientFunctor_map, hφ]
  simp only [isIso_comp_left_iff, isIso_comp_right_iff, Linear.isIso_units_smul_iff]

/-- Two abelian varieties are isomorphic with rational coefficients exactly when there is an
isogeny from one to the other. -/
theorem WithCoefficients.nonempty_iso_iff_exists_isIsogeny {X Y : WithCoefficients ℚ K} :
    Nonempty (X ≅ Y) ↔ ∃ f : X.toAbelianVariety ⟶ Y.toAbelianVariety, IsIsogeny f := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · obtain ⟨n, f, hn, hf⟩ := CoefficientHom.exists_zsmul_eq_ofHom (homLinearEquiv X Y e.hom)
    exact ⟨f, (isIso_iff_isIsogeny_of_zsmul_eq_ofHom hn hf).mp inferInstance⟩
  · have := hf.isIso_coefficientFunctor_map ℚ
    exact ⟨coefficientIso ℚ f⟩

/-- **An isogeny identifies the rational endomorphism algebras**: it becomes an isomorphism with
rational coefficients, and conjugation by that isomorphism is an algebra equivalence
(`AbelianVariety.coefficientEndAlgEquiv`). -/
noncomputable def IsIsogeny.end0AlgEquiv {f : A ⟶ B} (hf : IsIsogeny f) :
    End0 A ≃ₐ[ℚ] End0 B :=
  have := hf.isIso_coefficientFunctor_map ℚ
  coefficientEndAlgEquiv (coefficientIso ℚ f)

/-- The algebra equivalence induced by an isogeny `f` is conjugation by the rational isomorphism
`AbelianVariety.coefficientIso ℚ f`. -/
theorem IsIsogeny.end0AlgEquiv_def {f : A ⟶ B} (hf : IsIsogeny f) :
    hf.end0AlgEquiv =
      letI := hf.isIso_coefficientFunctor_map ℚ
      coefficientEndAlgEquiv (coefficientIso ℚ f) :=
  (rfl)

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

/-- An element `x` of the rational endomorphism algebra is a unit exactly when the integral
endomorphism `f = n • x`, for a nonzero integer `n`, is an isogeny. -/
theorem isUnit_iff_isIsogeny_of_one_tmul_eq_zsmul {x : End0 A} {n : ℤ} (hn : n ≠ 0) {f : A ⟶ A}
    (h : (1 : ℚ) ⊗ₜ[ℤ] End.ofHom f = n • x) : IsUnit x ↔ IsIsogeny f := by
  rw [← isUnit_smul_iff (Units.mk0 (n : ℚ) (Int.cast_ne_zero.mpr hn)) x, Units.smul_mk0,
    Int.cast_smul_eq_zsmul, ← h, ← isIso_rat_coefficientFunctor_map_iff_isIsogeny]
  exact isUnit_includeRight_iff_isIso_coefficientFunctor_map ℚ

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
