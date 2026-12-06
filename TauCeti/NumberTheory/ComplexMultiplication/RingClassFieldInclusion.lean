/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.Bauer.RationalPrimes
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RingClass.RationalPrimeSplitting
public import TauCeti.NumberTheory.ComplexMultiplication.IdealClass.Picard
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Kronecker
public import TauCeti.NumberTheory.NumberField.GeneratedField.Splitting
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation

/-!
# Ideal class invariants in the embedded ring class field

The elliptic invariant of each nonzero fractional ideal generates a subfield of every
compatible image of the ring class field. Kronecker’s congruence fixes the reduced invariant
under Frobenius at almost every split prime, so Bauer’s criterion gives the inclusion.

## Provenance

Cox, Theorem 11.1(ii), equations (11.29)–(11.31). The proof follows Xiangmiao Yin's
[formalization](https://github.com/SmwYin/XYin/blob/4a4dad60387ca9cda6ce6cf258a42a3438fc7d6e/XYin/PhD/Cox/Theorem11_1/Main.lean#L97-L216).
-/

public section

open Polynomial NumberField Filter Module UpperHalfPlane
open TauCeti.ModularForm TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

variable {K : IntermediateField ℚ ℂ} [NumberField K] [IsTotallyComplex K]
variable (O : NumberFieldOrder K) (hK : finrank ℚ K = 2)
variable (hσ : ¬ ComplexEmbedding.IsReal K.val.toRingHom)

/-- The first inclusion of Cox 11.1(ii) for every nonzero ideal of the quadratic order. -/
theorem generatedField_jInvariant_le_ringClassField (I : O.nonzeroFractionalIdeals)
    (e : ringClassField O →ₐ[K] ℂ) :
    generatedField K (O.jInvariant hK hσ I) ≤ (e.restrictScalars ℚ).fieldRange := by
  let x := O.jInvariant hK hσ I
  let M := generatedField K x
  let f := e.restrictScalars ℚ
  have hint := NumberFieldOrder.isIntegral_jInvariant hK hσ I
  have : NumberField M := generatedField_numberField K x hint
  have : FiniteDimensional ℚ f.fieldRange := f.equivFieldRange.toLinearEquiv.finiteDimensional
  have : NumberField f.fieldRange := {}
  have := isGalois_ringClassField_of_finrank_eq_two O hK
  have := IsGalois.of_algEquiv f.equivFieldRange
  apply IntermediateField.le_of_eventually_rational_split M f.fieldRange
  filter_upwards [eventually_split_generatedField_of_pow_eq K x hint,
    eventually_ncard_primesOver_ringClassField_eq_finrank_iff_exists_norm O hK]
    with p hgen hnorm hp hsplit
  have : Fact p.Prime := ⟨hp⟩
  have hs := (f.ncard_primesOver_fieldRange_eq_finrank_iff p).mp hsplit
  obtain ⟨a, ha, hn⟩ := (hnorm hp).mp hs
  have : FaithfulSMul (𝓞 K) (𝓞 (ringClassField O)) :=
    (faithfulSMul_iff_algebraMap_injective (𝓞 K) (𝓞 (ringClassField O))).mpr
      (RingOfIntegers.algebraMap.injective K (ringClassField O))
  apply hgen hp
  · rw [← RingOfIntegers.rank]
    exact Ideal.ncard_primesOver_eq_finrank_tower_bot (T := 𝓞 (ringClassField O))
      (Ideal.span {(p : ℤ)}) (by rwa [RingOfIntegers.rank])
  obtain ⟨τ, hj, hroot⟩ :=
    NumberFieldOrder.exists_isRoot_cyclicIsogenyPolynomial_of_norm hK hσ I hp.squarefree ha hn
  have hx : aevalAeval x x (modularPolynomial p) = 0 := by
    simpa only [x, hj, aevalAeval_j_modularPolynomial, Polynomial.IsRoot.def] using hroot
  intro P hP z hz
  have := hP.1
  have := hP.2
  have := P.charP_quotient_of_liesOver p
  apply (aevalAeval_self_modularPolynomial_eq_zero_iff p _).mp
  let g := (M.val.restrictScalars ℤ).comp ((Algebra.ofId (𝓞 M) M).restrictScalars ℤ)
  have hzD : aevalAeval z z (modularPolynomial p) = 0 := by
    have hg : Function.Injective g := M.val.injective.comp RingOfIntegers.coe_injective
    apply hg
    rw [Polynomial.map_aevalAeval, map_zero, show g z = x from hz]
    exact hx
  simpa only [Polynomial.map_aevalAeval, RingHom.toIntAlgHom_apply, map_zero] using
    congrArg (Ideal.Quotient.mk P).toIntAlgHom hzD

/-- The field of an invertible ideal class is contained in every compatible image of the
ring class field. -/
theorem generatedField_picJInvariant_le_ringClassField (c : Pic O)
    (e : ringClassField O →ₐ[K] ℂ) :
    generatedField K (IdealClassMonoid.picJInvariant hK hσ c) ≤
      (e.restrictScalars ℚ).fieldRange := by
  obtain ⟨I, rfl⟩ := O.mkPic_surjective c
  rw [IdealClassMonoid.picJInvariant_mkPic]
  exact generatedField_jInvariant_le_ringClassField O hK hσ _ e

end TauCeti.ClassFieldTheory
