/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Normalization.SpecIntegralClosure
public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Holomorphic
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Uniformization
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.PlaneNormalization
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.RationalPlaneArithmetic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.BivariatePolynomial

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

/-- The meromorphic functions on the compactified quotient with rational Fourier coefficients
at infinity and no poles away from the cusps. -/
def rationalModularFunctionsRegularOnUpperHalfPlane : Subring M :=
  (coeffSubfield (cuspDatumGamma0 n 1) ⊥).toSubring ⊓
    (MeromorphicFunction.holomorphicSubalgebra
      (Set.range (fun τ : ℍ ↦ ofQuotient (Γ := Γ₀) (Quotient.mk _ τ)))).toSubring

/-- Membership in the ring of regular modular functions tests the Fourier coefficients at
infinity and the values at the upper-half-plane orbits. -/
theorem mem_rationalModularFunctionsRegularOnUpperHalfPlane (f : M) :
    f ∈ rationalModularFunctionsRegularOnUpperHalfPlane n ↔
      f ∈ coeffSubfield (cuspDatumGamma0 n 1) ⊥ ∧
        ∀ τ : ℍ, f (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := by
  simp [rationalModularFunctionsRegularOnUpperHalfPlane,
    MeromorphicFunction.mem_holomorphicSubalgebra]

private abbrev fourierEmbedding : K →+* M :=
  (F₀).val.toRingHom.comp (rationalModularPolynomialPlaneFourierEquiv n).toRingHom

private theorem fourierEmbedding_range :
    ((fourierEmbedding n).comp (algebraMap Aₙ K)).range = (Algebra.adjoin ℚ {J, JN}).toSubring := by
  rw [← aevalAeval_range]
  ext f
  change (∃ a, fourierEmbedding n (algebraMap Aₙ K a) = f) ↔
    ∃ p : ℚ[X][Y], aevalAeval (R := ℚ) J JN p = f
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective a
    exact ⟨p, (rationalModularPolynomialPlaneFourierEquiv_algebraMap_mk n p).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨AdjoinRoot.mk Φℚ p, rationalModularPolynomialPlaneFourierEquiv_algebraMap_mk n p⟩

private theorem isIntegral_fourierEmbedding_iff (x : K) :
    _root_.IsIntegral Aₙ x ↔
      _root_.IsIntegral (Algebra.adjoin ℚ {J, JN}) (fourierEmbedding n x) := by
  let B := Algebra.adjoin ℚ {J, JN}
  let f := (fourierEmbedding n).comp (algebraMap Aₙ K)
  have hf : Function.Injective f :=
    (fourierEmbedding n).injective.comp (IsFractionRing.injective Aₙ K)
  let e : Aₙ ≃+* B := (RingEquiv.ofLeftInverse (Classical.choose_spec hf.hasLeftInverse)).trans
    (RingEquiv.subringCongr (fourierEmbedding_range n))
  have he : (fourierEmbedding n).comp (algebraMap Aₙ K) = (algebraMap B M).comp e.toRingHom := rfl
  change (algebraMap Aₙ K).IsIntegralElem x ↔ (algebraMap B M).IsIntegralElem (fourierEmbedding n x)
  rw [← RingHom.IsIntegralElem.map_iff (g := fourierEmbedding n) (fourierEmbedding n).injective, he]
  refine ⟨fun h ↦ h.of_comp, fun h ↦ ?_⟩
  apply RingHom.IsIntegralElem.of_comp (f := e.symm.toRingHom)
  simpa [RingHom.comp_assoc] using h

private theorem isIntegral_iff_regular (x : K) :
    _root_.IsIntegral Aₙ x ↔
      fourierEmbedding n x ∈ rationalModularFunctionsRegularOnUpperHalfPlane n := by
  have hx : fourierEmbedding n x ∈ coeffSubfield (cuspDatumGamma0 n 1) ⊥ :=
    mem_coeffIntermediateField.mp ((IntermediateField.mem_restrictScalars ℚ).mp
      (rationalModularPolynomialPlaneFourierEquiv n x).property)
  rw [mem_rationalModularFunctionsRegularOnUpperHalfPlane, and_iff_right hx,
    ← isIntegral_adjoin_jPair_rat_iff n hx]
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

/-- The map from the plane coordinate ring to regular modular functions given by the
two degeneracy invariants. -/
def rationalModularPolynomialRegularCoordinates :
    Aₙ →+* rationalModularFunctionsRegularOnUpperHalfPlane n :=
  ((fourierEmbedding n).comp (algebraMap Aₙ K)).codRestrict _ fun a ↦
    (isIntegral_iff_regular n (algebraMap Aₙ K a)).mp isIntegral_algebraMap

/-- On the spectrum of regular modular functions, a rational polynomial in the two plane
coordinates pulls back to its value at the two compactified invariants. -/
@[simp] theorem rationalModularPolynomialRegularCoordinates_mk (p : ℚ[X][Y]) :
    (rationalModularPolynomialRegularCoordinates n (AdjoinRoot.mk Φℚ p) : M) =
      aevalAeval (R := ℚ) J JN p :=
  rationalModularPolynomialPlaneFourierEquiv_algebraMap_mk n p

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

private def overNormalizationCongr {S T : Scheme} (f g : S ⟶ T)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g] (h : f = g) :
    Over.mk f.fromNormalization ≅ Over.mk g.fromNormalization := by
  subst g
  exact Iso.refl _

private def overIntegralClosure :
    Over.mk (η).fromNormalization ≅ Over.mk (Spec.algebraMap Aₙ (integralClosure Aₙ K)) := by
  have h : (η) = Spec.algebraMap Aₙ K := by rw [Spec.fromSpecStalk_eq']; rfl
  exact (overNormalizationCongr _ _ h) ≪≫
    Over.isoMk (normalizationSpecIso Aₙ K (integralClosure Aₙ K))
      normalizationSpecIso_hom_algebraMap

/-- Over the rational plane modular equation, its normalization is the spectrum of the
meromorphic functions with rational Fourier coefficients at infinity and no poles on the
upper half-plane. The plane coordinates pull back to the two degeneracy invariants. -/
def rationalModularPolynomialAnalyticNormalization :
    Over.mk (η).fromNormalization ≅
      Over.mk (Spec.map (CommRingCat.ofHom (rationalModularPolynomialRegularCoordinates n))) := by
  let e := rationalModularPolynomialIntegralClosureEquiv n
  refine (overIntegralClosure n) ≪≫ Over.isoMk (asIso (Spec.map e.symm.toCommRingCatIso.hom)) ?_
  change Spec.map e.symm.toCommRingCatIso.hom ≫ Spec.map _ = Spec.map _
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact e.symm_apply_eq.mpr rfl

local notation "ν" => Spec.map (CommRingCat.ofHom (rationalModularPolynomialRegularCoordinates n))

instance : IsFinite ν := by
  let e := rationalModularPolynomialAnalyticNormalization n
  have h : e.inv.left ≫ (η).fromNormalization = ν := Over.w e.inv
  rw [← h]
  infer_instance

instance : IsModification ν := by
  let e := rationalModularPolynomialAnalyticNormalization n
  have h : e.inv.left ≫ (η).fromNormalization = ν := Over.w e.inv
  rw [← h]
  infer_instance

end TauCeti.ModularForm
