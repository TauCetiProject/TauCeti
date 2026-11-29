/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
public import TauCeti.NumberTheory.NumberField.FinitePlace.PadicEmbedding
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.CMField.Extension
import TauCeti.NumberTheory.NumberField.ComplexConjugation.CMField
import TauCeti.NumberTheory.NumberField.Cyclotomic.InertCongruence
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# Induced primes of cyclotomic place labels

A `p`-adic embedding of `ℂ` gives a prime of the host at each cyclotomic place label.
At an inert prime, multiplication of a label by the class of `−p^j`, for odd `j`,
exchanges its induced prime with its complex conjugate. This is the arithmetic input for
using conjugate pairs of primes to separate the two ends of a long-row collision.

The induced prime and the signed partner relation are those of `New.Data.inducedPlace`
and `New.Data.IsExceptional.hasExceptionalOrbits` in
`New/UpperBound/Divisibility/MarkedPrimes.lean` of lsernau/grh-lean at `72fead1`.
-/

public noncomputable section

open NumberField NumberField.IsCMField IsCyclotomicExtension
open scoped NumberField Pointwise

namespace TauCeti.OneSidedBound.Parameters

variable {F : Type*} [NormedDivisionRing F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- The prime above `p` obtained by composing the host embedding of `u` with `ι`. -/
def hostPadicPrime (P : Parameters) (s p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) (u : (ZMod (P.q₁ s))ˣ) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 (P.hostField s)) :=
  (ι.comp (P.hostEmbedding s u).toRingHom).padicPrime p

/-- An integer belongs to the induced prime precisely when its image has norm less than one. -/
@[simp] theorem mem_hostPadicPrime_iff (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    (u : (ZMod (P.q₁ s))ˣ) {z : 𝓞 (P.hostField s)} :
    z ∈ (P.hostPadicPrime s p ι u).asIdeal ↔ ‖ι (P.hostEmbedding s u z)‖ < 1 :=
  RingHom.mem_padicPrime_iff _ _

/-- The induced prime contains the rational prime `p`. -/
theorem natCast_mem_hostPadicPrime (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    (u : (ZMod (P.q₁ s))ˣ) :
    (p : 𝓞 (P.hostField s)) ∈ (P.hostPadicPrime s p ι u).asIdeal :=
  (ι.comp (P.hostEmbedding s u).toRingHom).natCast_p_mem_padicPrime p

/-- An inert rational prime has residue degree two in the imaginary quadratic base. -/
private theorem inertiaDeg_baseField_of_legendreSym_eq_neg_one (P : Parameters)
    (hp : legendreSym P.d p = -1) : (Ideal.span {(p : 𝓞 P.baseField)}).inertiaDeg ℤ = 2 := by
  open Multiquadratic in
  have hχ : fundamentalDiscriminantChar (discr P.baseField)
      (isFundamentalDiscr_discr P.finrank_baseField) p = -1 := by
    have hfour : P.d % 4 = 3 := by have := P.d_mod_eight; omega
    have hD := P.discr_baseField.trans (oddPrimeDiscriminant_of_mod_four_eq_three hfour).symm
    have aux (D : ℤ) (hfund : D.IsFundamentalDiscr) (he : D = oddPrimeDiscriminant P.d) :
        fundamentalDiscriminantChar D hfund p = -1 := by
      subst D
      simpa only [Int.cast_natCast] using
        (fundamentalDiscriminantChar_oddPrimeDiscriminant P.odd_d (p : ℤ)).trans hp
    exact aux _ _ hD
  let Q := Ideal.span {(p : 𝓞 P.baseField)}
  have hQ : Q.IsPrime :=
    Multiquadratic.isPrime_span_natCast_of_fundamentalDiscriminantChar_discr_eq_neg_one
      P.finrank_baseField p hχ
  let : Q.LiesOver (Ideal.span {(p : ℤ)}) :=
    (TauCeti.NumberField.liesOver_span_natCast_iff hQ.ne_top).mpr (Ideal.subset_span rfl)
  apply Nat.pow_right_injective (Fact.out : p.Prime).two_le
  calc
    p ^ Q.inertiaDeg ℤ = Q.absNorm := Ideal.pow_inertiaDeg p Q
    _ = p ^ 2 := by
      dsimp only [Q]
      rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, P.finrank_baseField]

/-- The signed label of an inert prime power acts on the chosen root by the inverse power. -/
private theorem signedLabelAut_hostRoot (P : Parameters) (s : ℕ) {j : ℕ}
    (hp : legendreSym P.d p = -1) :
    (autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm
        (P.placeOfInt s (-((p ^ j : ℕ) : ℤ))) (P.hostRoot s) =
      (P.hostRoot s ^ (p ^ j))⁻¹ := by
  have hcop : p.Coprime (P.q₁ s) := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr fun h ↦ by
    have hsplit := P.legendreSym_eq_one_of_dvd_q₁ h
    rw [hp] at hsplit
    omega
  let a : ℤ := -((p ^ j : ℕ) : ℤ)
  have hunit : IsUnit (a : ZMod (P.q₁ s)) := by
    simpa only [a, Int.cast_neg, Int.cast_natCast, ZMod.coe_unitOfCoprime] using
      (ZMod.unitOfCoprime (p ^ j) (hcop.pow_left j)).isUnit.neg
  have hlabel : (P.placeOfInt s a : ZMod (P.q₁ s)) = a :=
    P.val_placeOfInt_of_isUnit s ((P.isUnit_intCast_q₁_iff s a).mp hunit)
  rw [autEquivPow_apply_of_pow_eq_one _ (P.irreducible_cyclotomic_baseField s) _
    (P.isPrimitiveRoot_hostRoot s).pow_eq_one, MulEquiv.apply_symm_apply, ← zpow_natCast]
  have hmod := (ZMod.intCast_eq_intCast_iff
    ((P.placeOfInt s a : ZMod (P.q₁ s)).val : ℤ) a (P.q₁ s)).mp (by simpa using hlabel)
  simpa only [a, zpow_neg, zpow_natCast] using
    TauCeti.zpow_eq_zpow_of_modEq (P.isPrimitiveRoot_hostRoot s).pow_eq_one hmod

/-- At a prime inert in the base, signed multiplication of the label by `−p^j`, with `j` odd,
induces the prime obtained by conjugating the host embedding. Inertness is expressed by the
Legendre symbol `−1`; it also forces `p` to be prime to the cyclotomic level. -/
theorem hostPadicPrime_signed_partner (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    (u : (ZMod (P.q₁ s))ˣ) (hp : legendreSym P.d p = -1) {j : ℕ} (hj : Odd j) :
    P.hostPadicPrime s p ι (u * P.placeOfInt s (-((p ^ j : ℕ) : ℤ))) =
      P.hostPadicPrime s p (ι.comp (starRingEnd ℂ)) u := by
  let E := P.hostField s
  let : Algebra.IsQuadraticExtension ℚ P.baseField := ⟨P.finrank_baseField⟩
  let : IsCMField P.baseField := IsCMField.ofCMExtension ℚ P.baseField
  let : IsCMField E := IsCMField.of_isCyclotomicExtension {P.q₁ s} P.baseField E
  let a : ℤ := -((p ^ j : ℕ) : ℤ)
  let σ := (autEquivPow E (P.irreducible_cyclotomic_baseField s)).symm (P.placeOfInt s a)
  have hemb (x : E) : P.hostEmbedding s (u * P.placeOfInt s a) x =
      P.hostEmbedding s u (σ x) := P.hostEmbedding_mul_apply s u _ x
  apply IsDedekindDomain.HeightOneSpectrum.asIdeal_injective
  ext z
  let Q := (P.hostPadicPrime s p (ι.comp (starRingEnd ℂ)) u).asIdeal
  let c := (complexConj E).restrictScalars ℚ
  -- The Frobenius congruence makes the signed step followed by conjugation preserve `Q`.
  have hdiv := (P.isPrimitiveRoot_hostRoot s).natCast_dvd_pow_sub_smul_complexConj_of_inert
    (inertiaDeg_baseField_of_legendreSym_eq_neg_one P hp) hj σ (signedLabelAut_hostRoot P s hp) z
  have hmem : z ^ (p ^ j) - (σ.restrictScalars ℚ * c) • z ∈ Q :=
    Ideal.mem_of_dvd Q hdiv (P.natCast_mem_hostPadicPrime s (ι.comp (starRingEnd ℂ)) u)
  have hz : z ∈ Q ↔ (σ.restrictScalars ℚ * c) • z ∈ Q := by
    rw [← (inferInstance : Q.IsPrime).pow_mem_iff_mem (p ^ j) (pow_pos (Fact.out : p.Prime).pos j)]
    exact ⟨fun h ↦ by simpa using Q.sub_mem h hmem,
      fun h ↦ by simpa using Q.add_mem hmem h⟩
  refine Iff.trans ?_ hz.symm
  rw [mem_hostPadicPrime_iff, mem_hostPadicPrime_iff, hemb]
  have hconj (x : E) : starRingEnd ℂ (P.hostEmbedding s u x) =
      P.hostEmbedding s u (complexConj E x) :=
    (complexEmbedding_complexConj E (P.hostEmbedding s u).toRingHom x).symm
  have hcomm (x : E) : complexConj E (σ x) = σ (complexConj E x) :=
    DFunLike.congr_fun (σ.restrictScalars ℚ).commute_complexConj.eq.symm x
  have hsmul : (((σ.restrictScalars ℚ * c) • z : 𝓞 E) : E) = σ (complexConj E z) := by
    rw [RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_smul_eq_apply]
    rfl
  have harg : starRingEnd ℂ (P.hostEmbedding s u (((σ.restrictScalars ℚ * c) • z : 𝓞 E) : E)) =
      P.hostEmbedding s u (σ z) := by
    rw [hsmul, hconj, hcomm, complexConj_apply_apply]
  simpa only [RingHom.comp_apply] using
    iff_of_eq (congrArg (fun x : ℂ ↦ ‖ι x‖ < 1) harg.symm)

end TauCeti.OneSidedBound.Parameters
