/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.SpecIntegralClosure
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Holomorphic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Plane.Rational.Normalization
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Plane.Rational.Arithmetic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.BivariatePolynomial
import TauCeti.FieldTheory.PrimeField
import TauCeti.RingTheory.Adjoin.RestrictScalars

/-!
# The regular modular functions on the rational plane normalization

On the compactification of $Γ₀(n)$, take the meromorphic functions whose Laurent coefficients
at infinity are rational and which have no pole on the upper half-plane. Their spectrum is
the normalization of the rational modular equation in its function field. The comparison
over the plane sends its two coordinates to $j(τ)$ and $j(nτ)$.

## References

* J. S. Milne, [Modular Functions and Modular Forms](https://www.jmilne.org/math/CourseNotes/MF.pdf)
  (Theorem 6.1 and §7).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup OnePoint Polynomial Subgroup UpperHalfPlane
open Subgroup.CompactifiedQuotient TauCeti.AlgebraicGeometry TauCeti.ModularGroup
open TauCeti.RiemannSurface
open scoped MatrixGroups Polynomial.Bivariate

namespace TauCeti.ModularForm

variable (n : ℕ) [NeZero n]

local notation "Γ₀" => Subgroup.map sl2zToPSL2R (Gamma0 n)
local notation "M" => MeromorphicFunction (Subgroup.CompactifiedQuotient Γ₀)
local notation "F₀" => IntermediateField.restrictScalars ℚ
  (coeffIntermediateField (cuspDatumGamma0 n 1) (⊥ : Subfield ℂ))
local notation "Aₙ" => RationalModularPolynomialCoordinateRing n
local notation "P" => rationalModularPolynomialPlane n
local notation "K" => Scheme.functionField P
local notation "η" => Scheme.fromSpecStalk P (genericPoint P)
local notation "J" => compactifiedQuotientComap (map_sl2zToPSL2R_le_range_psl2zToPSL2R (Gamma0 n))
  jMeromorphicFunction
local notation "JN" => scaledJMeromorphicFunction n
local notation "Φℚ" => map (mapRingHom (Int.castRingHom ℚ)) (modularPolynomial n)
local notation "K₀" => (⊥ : Subfield ℂ)

/-- The meromorphic functions on the compactified quotient with rational Fourier coefficients
at infinity and no poles away from the cusps. -/
def rationalModularFunctionsRegularOnUpperHalfPlane : Subring M :=
  (coeffSubfield (cuspDatumGamma0 n 1) ⊥).toSubring ⊓
    (MeromorphicFunction.holomorphicSubalgebra
      (Set.range (fun τ : ℍ ↦ ofQuotient (Γ := Γ₀) (Quotient.mk _ τ)))).toSubring

/-- Membership in the ring of regular modular functions tests the Fourier coefficients at
infinity and the values at the upper-half-plane orbits. -/
@[simp]
theorem mem_rationalModularFunctionsRegularOnUpperHalfPlane (f : M) :
    f ∈ rationalModularFunctionsRegularOnUpperHalfPlane n ↔
      f ∈ coeffSubfield (cuspDatumGamma0 n 1) ⊥ ∧
        ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := by
  simp [rationalModularFunctionsRegularOnUpperHalfPlane,
    MeromorphicFunction.mem_holomorphicSubalgebra]

private abbrev fourierEmbedding : K →+* M :=
  (F₀).val.toRingHom.comp (rationalModularPolynomialPlaneFourierEquiv n).toRingHom

private theorem fourierEmbedding_apply (z : K) :
    fourierEmbedding n z = (rationalModularPolynomialPlaneFourierEquiv n z : M) :=
  rfl

/-- The image of the plane coordinate ring under the Fourier embedding is the algebra generated
by the two degeneracy invariants over the prime field. -/
private theorem exists_fourierEmbedding_algebraMap_eq_iff (f : M) :
    (∃ a : Aₙ, fourierEmbedding n (algebraMap Aₙ K a) = f) ↔ f ∈ Algebra.adjoin K₀ {J, JN} := by
  rw [← Subalgebra.mem_restrictScalars ℚ,
    TauCeti.Algebra.restrictScalars_adjoin_of_surjective (algebraMap_rat_bot_surjective ℂ),
    ← aevalAeval_range, AlgHom.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    exact ⟨p,
      by rw [fourierEmbedding_apply, rationalModularPolynomialPlaneFourierEquiv_algebraMap_mk]⟩
  · rintro ⟨p, rfl⟩
    exact ⟨AdjoinRoot.mk Φℚ p,
      by rw [fourierEmbedding_apply, rationalModularPolynomialPlaneFourierEquiv_algebraMap_mk]⟩

private theorem isIntegral_fourierEmbedding_iff (x : K) :
    _root_.IsIntegral Aₙ x ↔
      _root_.IsIntegral (Algebra.adjoin K₀ {J, JN}) (fourierEmbedding n x) := by
  let B := Algebra.adjoin K₀ {J, JN}
  have hf : Function.Injective ((fourierEmbedding n).comp (algebraMap Aₙ K)) :=
    (fourierEmbedding n).injective.comp (IsFractionRing.injective Aₙ K)
  -- The coordinate functions identify the coordinate ring with `B`.
  let g : Aₙ →+* B := ((fourierEmbedding n).comp (algebraMap Aₙ K)).codRestrict B fun a ↦
    (exists_fourierEmbedding_algebraMap_eq_iff n _).mp ⟨a, rfl⟩
  have hg : Function.Bijective g := by
    refine ⟨RingHom.injective_codRestrict.mpr hf, fun y ↦ ?_⟩
    obtain ⟨a, ha⟩ := (exists_fourierEmbedding_algebraMap_eq_iff n y).mpr y.property
    exact ⟨a, Subtype.ext ha⟩
  let e := RingEquiv.ofBijective g hg
  have he : (fourierEmbedding n).comp (algebraMap Aₙ K) = (algebraMap B M).comp e.toRingHom := by
    refine RingHom.ext fun a ↦ ?_
    simp [e, g]
  unfold _root_.IsIntegral
  rw [← RingHom.IsIntegralElem.map_iff (g := fourierEmbedding n) (fourierEmbedding n).injective,
    he]
  refine ⟨fun h ↦ h.of_comp, fun h ↦ ?_⟩
  apply RingHom.IsIntegralElem.of_comp (f := e.symm.toRingHom)
  simpa [RingHom.comp_assoc] using h

private theorem isIntegral_iff_regular (x : K) :
    _root_.IsIntegral Aₙ x ↔
      fourierEmbedding n x ∈ rationalModularFunctionsRegularOnUpperHalfPlane n := by
  have hx : fourierEmbedding n x ∈ coeffSubfield (cuspDatumGamma0 n 1) ⊥ := by
    rw [fourierEmbedding_apply]
    exact mem_coeffIntermediateField.mp ((IntermediateField.mem_restrictScalars ℚ).mp
      (rationalModularPolynomialPlaneFourierEquiv n x).property)
  rw [mem_rationalModularFunctionsRegularOnUpperHalfPlane, and_iff_right hx,
    ← isIntegral_adjoin_jMeromorphicFunction_scaledJMeromorphicFunction_iff_of_mem_coeffSubfield
      n hx]
  exact isIntegral_fourierEmbedding_iff n x

/-- The integral closure of the plane coordinate ring in its generic stalk is the ring of
meromorphic functions with rational Fourier coefficients and no poles on the upper half-plane. -/
def rationalModularPolynomialIntegralClosureEquiv :
    integralClosure Aₙ K ≃+* rationalModularFunctionsRegularOnUpperHalfPlane n := by
  let i := (fourierEmbedding n).restrict (integralClosure Aₙ K)
    (rationalModularFunctionsRegularOnUpperHalfPlane n) fun x hx ↦
      (isIntegral_iff_regular n x).mp hx
  refine RingEquiv.ofBijective i ⟨?_, ?_⟩
  · intro x y h
    have hxy : fourierEmbedding n (x : K) = fourierEmbedding n (y : K) :=
      congrArg (fun z : rationalModularFunctionsRegularOnUpperHalfPlane n ↦ (z : M)) h
    exact Subtype.ext ((fourierEmbedding n).injective hxy)
  · intro y
    let t : F₀ := ⟨y, (IntermediateField.mem_restrictScalars ℚ).mpr
      (mem_coeffIntermediateField.mpr y.property.1)⟩
    obtain ⟨x, hx⟩ := (rationalModularPolynomialPlaneFourierEquiv n).surjective t
    have he : fourierEmbedding n x = y := congrArg Subtype.val hx
    refine ⟨⟨x, (isIntegral_iff_regular n x).mpr (he ▸ y.property)⟩, Subtype.ext he⟩

/-- An integral element of the generic stalk goes to its image in the rational Fourier
coefficient field. -/
@[simp]
theorem coe_rationalModularPolynomialIntegralClosureEquiv (x : integralClosure Aₙ K) :
    (rationalModularPolynomialIntegralClosureEquiv n x : M) =
      (rationalModularPolynomialPlaneFourierEquiv n x : M) :=
  (rfl)

/-- The inverse comparison sends a regular modular function to the element of the generic stalk
with the same image in the rational Fourier coefficient field. -/
@[simp]
theorem coe_rationalModularPolynomialIntegralClosureEquiv_symm
    (y : rationalModularFunctionsRegularOnUpperHalfPlane n) :
    ((rationalModularPolynomialIntegralClosureEquiv n).symm y : K) =
      (rationalModularPolynomialPlaneFourierEquiv n).symm
        ⟨y, (IntermediateField.mem_restrictScalars ℚ).mpr (mem_coeffIntermediateField.mpr
          ((mem_rationalModularFunctionsRegularOnUpperHalfPlane n y).mp y.property).1)⟩ := by
  rw [AlgEquiv.eq_symm_apply]
  apply Subtype.ext
  rw [← coe_rationalModularPolynomialIntegralClosureEquiv, RingEquiv.apply_symm_apply]

/-- The map from the plane coordinate ring to regular modular functions given by the
two degeneracy invariants. -/
def rationalModularPolynomialRegularCoordinates :
    Aₙ →+* rationalModularFunctionsRegularOnUpperHalfPlane n :=
  ((fourierEmbedding n).comp (algebraMap Aₙ K)).codRestrict _ fun a ↦
    (isIntegral_iff_regular n (algebraMap Aₙ K a)).mp isIntegral_algebraMap

/-- A plane coordinate function goes to its image in the rational Fourier coefficient field. -/
theorem coe_rationalModularPolynomialRegularCoordinates (a : Aₙ) :
    (rationalModularPolynomialRegularCoordinates n a : M) =
      (rationalModularPolynomialPlaneFourierEquiv n (algebraMap Aₙ K a) : M) :=
  (rfl)

/-- The map to regular modular functions sends the class of a rational polynomial in the two
plane coordinates to its value at the two degeneracy invariants. -/
@[simp] theorem rationalModularPolynomialRegularCoordinates_mk (p : ℚ[X][Y]) :
    (rationalModularPolynomialRegularCoordinates n (AdjoinRoot.mk Φℚ p) : M) =
      aevalAeval (R := ℚ) J JN p := by
  rw [coe_rationalModularPolynomialRegularCoordinates,
    rationalModularPolynomialPlaneFourierEquiv_algebraMap_mk]

/-- At an upper-half-plane orbit, every rational plane coordinate evaluates at the algebraic
$j$-invariants of the Weierstrass curves with periods $(τ,1)$ and $(nτ,1)$. -/
theorem rationalModularPolynomialRegularCoordinates_mk_apply (p : ℚ[X][Y]) (τ : ℍ) :
    (rationalModularPolynomialRegularCoordinates n (AdjoinRoot.mk Φℚ p) : M)
        (ofQuotient (Quotient.mk _ τ)) =
      ((aevalAeval (R := ℚ) τ.periodPair.weierstrassCurve.j
        (TauCeti.scaleGL n • τ).periodPair.weierstrassCurve.j p : ℂ) : OnePoint ℂ) := by
  simpa only [rationalModularPolynomialRegularCoordinates_mk, weierstrassCurve_j_periodPair,
    aevalAeval_map_of_comp_eq (IsScalarTower.algebraMap_eq ℚ ℂ M).symm,
    aevalAeval_map_of_comp_eq (IsScalarTower.algebraMap_eq ℚ ℂ ℂ).symm] using
    (MeromorphicFunction.aevalAeval_apply_of_eq_coe (f := J) (g := JN)
      (t := ofQuotient (Quotient.mk _ τ)) (x := j τ) (y := j (TauCeti.scaleGL n • τ))
      (by simp) (by simp) (p.map (mapRingHom (algebraMap ℚ ℂ))))

/-- Over the rational plane modular equation, its normalization is the spectrum of the
meromorphic functions with rational Fourier coefficients at infinity and no poles on the
upper half-plane. The plane coordinates pull back to the two degeneracy invariants. -/
def rationalModularPolynomialAnalyticNormalization :
    Over.mk (η).fromNormalization ≅
      Over.mk (Spec.map (CommRingCat.ofHom (rationalModularPolynomialRegularCoordinates n))) := by
  let e := rationalModularPolynomialIntegralClosureEquiv n
  refine overNormalizationSpecIso Aₙ K (integralClosure Aₙ K)
      (fromSpecStalk_genericPoint_spec_eq_algebraMap Aₙ) ≪≫
      Over.isoMk (asIso (Spec.map e.symm.toCommRingCatIso.hom)) ?_
  simp only [asIso_hom, Over.mk_hom, ← Spec.map_comp]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun a ↦ ?_)
  simp [e, RingEquiv.symm_apply_eq, Subtype.ext_iff,
    coe_rationalModularPolynomialRegularCoordinates]

/-- The identification of the normalization with the spectrum of regular modular functions sends
the map from the generic stalk to the spectrum of the inclusion of the regular modular functions
into the generic stalk. -/
@[reassoc]
theorem toNormalization_rationalModularPolynomialAnalyticNormalization_hom_left :
    (η).toNormalization ≫ (rationalModularPolynomialAnalyticNormalization n).hom.left =
      Spec.map (CommRingCat.ofHom ((algebraMap (integralClosure Aₙ K) K).comp
        (rationalModularPolynomialIntegralClosureEquiv n).symm.toRingHom)) := by
  simp only [rationalModularPolynomialAnalyticNormalization, Iso.trans_hom, Over.comp_left,
    Over.isoMk_hom_left, asIso_hom, toNormalization_overNormalizationSpecIso_hom_left_assoc,
    ← Spec.map_comp, RingEquiv.toCommRingCatIso_hom, ← CommRingCat.ofHom_comp,
    RingEquiv.toRingHom_eq_coe]

local notation "ν" => Spec.map (CommRingCat.ofHom (rationalModularPolynomialRegularCoordinates n))

/-- The identification of the normalization with the spectrum of regular modular functions lies
over the rational plane modular equation. -/
@[reassoc]
theorem rationalModularPolynomialAnalyticNormalization_inv_left_comp_fromNormalization :
    (rationalModularPolynomialAnalyticNormalization n).inv.left ≫ (η).fromNormalization = ν := by
  simpa using Over.w (rationalModularPolynomialAnalyticNormalization n).inv

/-- The spectrum of the regular rational modular functions is finite over the rational modular
plane curve. -/
instance : IsFinite ν := by
  rw [← rationalModularPolynomialAnalyticNormalization_inv_left_comp_fromNormalization]
  infer_instance

/-- The spectrum of the regular rational modular functions is a modification of the rational
modular plane curve. -/
instance : IsModification ν := by
  rw [← rationalModularPolynomialAnalyticNormalization_inv_left_comp_fromNormalization]
  infer_instance

end TauCeti.ModularForm
