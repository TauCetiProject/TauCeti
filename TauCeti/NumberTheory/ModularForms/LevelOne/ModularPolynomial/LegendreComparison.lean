/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.LevelOnePoints
public import TauCeti.AlgebraicGeometry.ModularCurve.LegendreInvariants

/-!
# Geometric realization of invariants by the normalized level-one modular equation

Identifying the Legendre parameter line with the normalized modular equation realizes every
scheme-valued natural invariant on elliptic curves over algebraically closed fields.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Polynomial Opposite
open scoped Polynomial.Bivariate

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry

local notation "A₁" => ModularPolynomialCoordinateRing 1 ℚ
local notation "Qpt" => Spec (CommRingCat.of ℚ)
local notation "L" => LegendreRing ℚ
local notation "η" => Scheme.fromSpecStalk (modularPolynomialPlane 1 ℚ)
  (genericPoint (modularPolynomialPlane 1 ℚ))


/-- The affine line of Legendre invariants, with parameter `j / 256`, identifies with the normalized
rational modular equation at level one. -/
noncomputable def legendreParameterNormalizationIso : Spec (.of ℚ[X]) ≅ (η).normalization :=
  let e : A₁ ≃+* ℚ[X] := (modularPolynomialCoordinateRingOneEquiv ℚ).toRingEquiv.trans
    (algEquivCMulXAddC ((256 : ℕ) : ℚ) 0).toRingEquiv
  asIso (Spec.map (RingEquiv.toCommRingCatIso (R := A₁) e).hom) ≪≫
    (asIso (η).fromNormalization).symm

/-- On the rational Legendre family the parameter map and the classifying morphism agree. -/
theorem comp_legendreParameterNormalizationIso_hom :
    Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] L)) ≫ legendreParameterNormalizationIso.hom =
      toLevelOneModularPolynomialNormalization EllObj.rationalLegendre.curve
        EllObj.rationalLegendre.structureMap := by
  apply injective_levelOneNormalizationCoordinate
  rw [levelOneNormalizationCoordinate_toLevelOneModularPolynomialNormalization]
  let e : A₁ ≃+* ℚ[X] := (modularPolynomialCoordinateRingOneEquiv ℚ).toRingEquiv.trans
    (algEquivCMulXAddC ((256 : ℕ) : ℚ) 0).toRingEquiv
  rw [levelOneNormalizationCoordinate]
  simp only [legendreParameterNormalizationIso, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← Spec.map_comp]
  let a := Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 ℚ) (C (X : ℚ[X]))
  let f := (RingEquiv.toCommRingCatIso (R := A₁) e).hom ≫ CommRingCat.ofHom (algebraMap ℚ[X] L)
  have h := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality f) a
  refine h.symm.trans ?_
  change (Scheme.ΓSpecIso (.of L)).inv ((algebraMap ℚ[X] L) (e a)) = _
  rw [WeierstrassCurve.j_toEllipticCurveGeom, LegendreRing.freyCurve_one_neg_lambda_j]
  congr 1
  change (algebraMap ℚ[X] L) ((algEquivCMulXAddC ((256 : ℕ) : ℚ) 0)
    (modularPolynomialCoordinateRingOneEquiv ℚ
      (Ideal.Quotient.mk (modularPolynomialPlaneIdeal 1 ℚ) (C (X : ℚ[X]))))) = _
  rw [modularPolynomialCoordinateRingOneEquiv_mk ℚ, eval_C, algEquivCMulXAddC_apply]
  simp only [map_zero, add_zero, aeval_X, map_mul]
  rw [Polynomial.C_eq_natCast, map_natCast, Nat.cast_ofNat]

/-- A scheme-valued natural invariant admits a morphism out of the normalization which realizes
its values on every geometric elliptic curve. -/
theorem exists_levelOneNormalization_invariant_geometricPoints {T : Scheme.{0}}
    (t : ∀ X : EllObj Qpt, X.base ⟶ T)
    (ht : ∀ {W X : EllObj Qpt} (f : W ⟶ X), f.base ≫ t X = t W) :
    ∃ k : (η).normalization ⟶ T, ∀ (K : Type) [Field K] [IsAlgClosed K]
      (s : Spec (.of K) ⟶ Qpt) (E : EllipticCurveGeom (Spec (.of K))),
      toLevelOneModularPolynomialNormalization E s ≫ k = t ⟨Spec (.of K), s, E⟩ := by
  obtain ⟨k, hk, -⟩ := EllObj.existsUnique_invariant_rationalLegendre_desc t ht
  refine ⟨legendreParameterNormalizationIso.inv ≫ k, ?_⟩
  intro K _ _ s E
  let C := EllObj.rationalLegendre.curve
  let i := Spec.map (CommRingCat.ofHom (algebraMap ℚ[X] L))
  let v := toLevelOneModularPolynomialNormalization E s
  obtain ⟨g, hg⟩ := surjective_rationalLegendre_geometricPoints K
    (v ≫ legendreParameterNormalizationIso.inv)
  change g ≫ i = v ≫ legendreParameterNormalizationIso.inv at hg
  have hs : g ≫ EllObj.rationalLegendre.structureMap = s := by
    apply Spec.preimage_injective
    exact CommRingCat.hom_ext (RingHom.ext_rat _ _)
  let Z : EllObj Qpt := ⟨Spec (.of K), s, C.baseChange g⟩
  let ρ : Z ⟶ EllObj.rationalLegendre :=
    { base := g
      base_structureMap := hs
      total := (C.baseChangeIso g).hom ≫ Limits.pullback.fst _ _
      isPullback := C.isPullback_baseChange g
      zero_total := (C.zero_baseChangeIso_hom_assoc g _).trans (pullbackSection_fst _ _ _ _) }
  have hv : toLevelOneModularPolynomialNormalization (C.baseChange g) s = v := by
    have hnat := comp_toLevelOneModularPolynomialNormalization EllObj.rationalLegendre.structureMap
      ρ.isPullback ρ.zero_total
    change g ≫ toLevelOneModularPolynomialNormalization C EllObj.rationalLegendre.structureMap =
      toLevelOneModularPolynomialNormalization (C.baseChange g) (g ≫ _) at hnat
    rw [hs] at hnat
    calc
      _ = g ≫ toLevelOneModularPolynomialNormalization C EllObj.rationalLegendre.structureMap :=
        hnat.symm
      _ = (g ≫ i) ≫ legendreParameterNormalizationIso.hom := by
        rw [Category.assoc, comp_legendreParameterNormalizationIso_hom]
      _ = v := by rw [hg, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hj : (C.baseChange g).j = E.j := by
    simpa only [v, levelOneNormalizationCoordinate_toLevelOneModularPolynomialNormalization] using
      congrArg levelOneNormalizationCoordinate hv
  change v ≫ legendreParameterNormalizationIso.inv ≫ k = _
  rw [← Category.assoc, ← hg, Category.assoc]
  exact (congrArg (g ≫ ·) hk).trans ((ht ρ).trans (EllObj.invariant_eq_of_j_eq t ht s hj))

end TauCeti.ModularForm
