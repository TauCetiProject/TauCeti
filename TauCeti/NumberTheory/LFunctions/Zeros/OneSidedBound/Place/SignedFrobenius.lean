/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Frobenius
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.HostField
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Compositum
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Signed Frobenius in the quadratic cyclotomic host

Away from the cyclotomic level and the base discriminant, arithmetic Frobenius raises
roots of unity to the rational prime and acts on the quadratic generator by the Legendre
symbol. Using the places indexed over the fixed quadratic embedding, the cyclotomic
label is therefore `χ(p) * p`: when `χ(p) = -1`, complex conjugation accounts for the
change of base embedding and inverts the cyclotomic generator.

The signed coordinates are those of `New.Parameters.frobElem` in
`grh/src/New/Derivatives/Field/PrimeDecomposition.lean` of lsernau/grh-lean at `72fead1`.
For the arithmetic Frobenius and the cyclotomic splitting law, see Neukirch,
*Algebraic Number Theory*, Chapter I, §§9–10.
-/

public section

open NumberField NumberField.IsCMField Ideal IsCyclotomicExtension

namespace TauCeti.OneSidedBound.Parameters

private theorem arithFrobAt_apply_baseRoot (P : Parameters) (s : ℕ) {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ P.q₁ s * P.d) (Q : Ideal (𝓞 (P.hostField s)))
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {σ : P.hostField s ≃ₐ[ℚ] P.hostField s}
    (hσ : IsArithFrobAt ℤ σ Q) :
    σ (algebraMap P.baseField (P.hostField s) P.baseRoot) =
      legendreSym P.d p • algebraMap P.baseField (P.hostField s) P.baseRoot := by
  have hodd : p ≠ 2 := fun h ↦ hp (h ▸
    (P.two_dvd_q₀.trans (P.q₀_dvd_q₁ s)).trans (dvd_mul_right ..))
  have hdvd : ¬ (p : ℤ) ∣ -(P.d : ℤ) := by
    rw [dvd_neg, Int.natCast_dvd_natCast]
    exact fun h ↦ hp (h.trans (dvd_mul_left ..))
  have hsq : (algebraMap P.baseField (P.hostField s) P.baseRoot) ^ 2 =
      algebraMap ℤ (P.hostField s) (-(P.d : ℤ)) := by
    rw [← map_pow, P.baseRoot_sq]
    simp
  have hrec : legendreSym p (-(P.d : ℤ)) = legendreSym P.d p := by
    rw [← Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three
      (by have := P.d_mod_eight; omega)]
    exact Multiquadratic.legendreSym_oddPrimeDiscriminant_eq_legendreSym
      (by have := P.d_mod_eight; omega) hodd
  rw [NumberField.isArithFrobAt_apply_sqrt hodd hdvd hsq Q hσ, hrec]

private theorem complexConj_algebraMap_baseRoot (P : Parameters) (s : ℕ) :
    complexConj (P.hostField s) (algebraMap P.baseField (P.hostField s) P.baseRoot) =
      -(algebraMap P.baseField (P.hostField s) P.baseRoot) := by
  apply (P.hostField s).val.injective
  rw [complexEmbedding_complexConj _ (P.hostField s).val.toRingHom]
  -- In the fixed complex embedding the quadratic generator is the chosen square root of `-d`.
  have hval : (P.hostField s).val.toRingHom
      (algebraMap P.baseField (P.hostField s) P.baseRoot) = (P.baseRoot : ℂ) :=
    (IsScalarTower.algebraMap_apply P.baseField (P.hostField s) ℂ P.baseRoot).symm
  rw [map_neg, hval, P.coe_baseRoot]
  exact QuadraticAlgebra.conj_sqrtRadicand (neg_nonpos.mpr (Nat.cast_nonneg _))

-- The sign in the relative label cancels the inversion from complex conjugation.
private theorem signed_placeOfInt_apply_hostRoot (P : Parameters) (s p : ℕ) (ε : ℤ)
    (hp : p.Coprime (P.q₁ s)) (hε : ε = 1 ∨ ε = -1) :
    (((autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm
      (P.placeOfInt s (ε * p))).restrictScalars ℚ *
      ((complexConj (P.hostField s)).restrictScalars ℚ) ^
        (if ε = 1 then (0 : ℕ) else 1)) (P.hostRoot s) = P.hostRoot s ^ p := by
  let E := P.hostField s
  let ζ := P.hostRoot s
  let c := (complexConj E).restrictScalars ℚ
  let u := P.placeOfInt s (ε * p)
  let τ := (autEquivPow E (P.irreducible_cyclotomic_baseField s)).symm u
  have hζ : IsPrimitiveRoot ζ (P.q₁ s) := P.isPrimitiveRoot_hostRoot s
  have hτζ : τ ζ = ζ ^ (ε * (p : ℤ)) := by
    have hpu : IsUnit (p : ZMod (P.q₁ s)) := (ZMod.unitOfCoprime p hp).isUnit
    have hu : IsUnit ((ε * (p : ℤ) : ℤ) : ZMod (P.q₁ s)) := by
      rcases hε with h | h <;> simpa [h] using hpu
    have hv := P.val_placeOfInt_of_isUnit s ((P.isUnit_intCast_q₁_iff s _).mp hu)
    have hz := autEquivPow_apply_of_pow_eq_one E (P.irreducible_cyclotomic_baseField s)
      τ hζ.pow_eq_one
    rw [MulEquiv.apply_symm_apply] at hz
    rw [hz, ← zpow_natCast]
    let z := Units.mk0 ζ (hζ.ne_zero (P.q₁_pos s).ne')
    have hzval : (z : E) = ζ := Units.val_mk0 _
    have he : ((u : ZMod (P.q₁ s)).val : ℤ) ≡ ε * (p : ℤ) [ZMOD (orderOf z : ℤ)] := by
      rw [← orderOf_units, hzval, ← hζ.eq_orderOf, ← ZMod.intCast_eq_intCast_iff,
        Int.cast_natCast, ZMod.natCast_zmod_val]
      exact hv
    simpa [z] using congrArg (fun t : Eˣ ↦ (t : E)) (zpow_eq_zpow_iff_modEq.mpr he)
  -- Use the local names to match the evaluation identities without unfolding the host.
  change (τ.restrictScalars ℚ * c ^ (if ε = 1 then (0 : ℕ) else 1)) ζ = ζ ^ p
  have hcζ : c ζ = ζ⁻¹ := eq_inv_of_mul_eq_one_right
    (mul_complexConj_eq_one_of_pow_eq (P.q₁_pos s).ne' hζ.pow_eq_one (by simp))
  rcases hε with h | h
  · simp [h, hτζ]
  · simp [h, hcζ, hτζ, AlgEquiv.mul_apply]

/-- At a rational prime `p` not dividing the host level or `d`, arithmetic Frobenius is the
relative automorphism at the label `χ(p) * p`, composed with complex conjugation exactly
when the quadratic character `χ(p) = (p/d)` is negative. -/
theorem isArithFrobAt_eq_signed_placeOfInt (P : Parameters) (s : ℕ) {p : ℕ} [Fact p.Prime]
    (hp : ¬ p ∣ P.q₁ s * P.d) (Q : Ideal (𝓞 (P.hostField s)))
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {σ : P.hostField s ≃ₐ[ℚ] P.hostField s}
    (hσ : IsArithFrobAt ℤ σ Q) :
    σ = ((autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm
      (P.placeOfInt s (legendreSym P.d p * p))).restrictScalars ℚ *
      ((complexConj (P.hostField s)).restrictScalars ℚ) ^
        (if legendreSym P.d p = 1 then (0 : ℕ) else 1) := by
  let E := P.hostField s
  let ζ := P.hostRoot s
  let c := (complexConj E).restrictScalars ℚ
  let ε := legendreSym P.d p
  let u := P.placeOfInt s (ε * p)
  let τ := (autEquivPow E (P.irreducible_cyclotomic_baseField s)).symm u
  have hpq : ¬ p ∣ P.q₁ s := fun h ↦ hp (h.trans (dvd_mul_right ..))
  have hpd : p ≠ P.d := fun h ↦ hp (h ▸ dvd_mul_left _ _)
  have hε : ε = 1 ∨ ε = -1 := legendreSym.eq_one_or_neg_one _ (by
    rw [Int.cast_natCast]
    exact (ZMod.natCast_eq_zero_iff p P.d).not.mpr fun h ↦
      hpd ((Fact.out : p.Prime).dvd_iff_eq P.prime_d.ne_one |>.mp h))
  have hζ : IsPrimitiveRoot ζ (P.q₁ s) := P.isPrimitiveRoot_hostRoot s
  have hζσ : σ ζ = ζ ^ p := by
    have hmem : (P.q₁ s : 𝓞 E) ∉ Q := by
      simpa using (Q.algebraMap_mem_iff_dvd_of_liesOver (P.q₁ s : ℤ)).not.mpr
        (Int.natCast_dvd_natCast.not.mpr hpq)
    have h := hσ.apply_of_pow_eq_one hζ.toInteger_isPrimitiveRoot.pow_eq_one hmem
    rw [Q.natCard_quotient_under_of_liesOver (n := p)] at h
    simpa [MulSemiringAction.toAlgHom_apply, NumberField.algebraMap_smul_eq_apply,
      ← RingOfIntegers.coe_eq_algebraMap, IsPrimitiveRoot.coe_toInteger] using
        congrArg (algebraMap (𝓞 E) E) h
  let ρ := τ.restrictScalars ℚ * c ^ (if ε = 1 then (0 : ℕ) else 1)
  have : Algebra.IsQuadraticExtension ℚ P.baseField := ⟨P.finrank_baseField⟩
  apply hζ.algEquiv_eq_of_restrictNormal_eq_of_apply_eq (L := P.baseField) (τ := ρ)
  · apply AlgEquiv.coe_toAlgHom_injective
    refine IntermediateField.algHom_ext_of_eq_adjoin ℚ P.baseField_eq_adjoin ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    apply (algebraMap P.baseField E).injective
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictNormal_commutes]
    suffices ∀ y : P.baseField, (y : ℂ) = (P.baseRoot : ℂ) →
        σ (algebraMap P.baseField E y) = ρ (algebraMap P.baseField E y) by
      exact this _ P.coe_baseRoot.symm
    intro y hy
    rw [Subtype.ext hy]
    have h : σ (algebraMap P.baseField E P.baseRoot) =
        ε • algebraMap P.baseField E P.baseRoot := P.arithFrobAt_apply_baseRoot s hp Q hσ
    rw [h]
    rcases hε with h₁ | h₁
    · simp [ρ, h₁]
    · have hc : complexConj E (algebraMap P.baseField E P.baseRoot) =
          -(algebraMap P.baseField E P.baseRoot) := P.complexConj_algebraMap_baseRoot s
      simp [ρ, h₁, c, hc]
  · exact hζσ.trans (P.signed_placeOfInt_apply_hostRoot s p ε
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpq) hε).symm

end TauCeti.OneSidedBound.Parameters
