/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Frobenius
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Field
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Galois
import TauCeti.NumberTheory.Multiquadratic.Legendre.PrimeDiscriminant.Basic
import TauCeti.NumberTheory.NumberField.CMField.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.Compositum
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius.Basic
import TauCeti.NumberTheory.NumberField.Cyclotomic.InertCongruence
import TauCeti.NumberTheory.NumberField.Frobenius

/-!
# Signed Frobenius in the quadratic cyclotomic host

Away from the cyclotomic level and the base discriminant, arithmetic Frobenius raises
roots of unity to the rational prime and acts on the quadratic generator by the Legendre
symbol. Using the places indexed over the fixed quadratic embedding, the cyclotomic
label is therefore `χ(p) * p`: when `χ(p) = -1`, complex conjugation accounts for the
change of base embedding and inverts the cyclotomic generator.

For an inert prime `p` and an odd exponent `e`, the signed automorphism attached to
`u(-p ^ e)` followed by complex conjugation acts as the `p ^ e`-th power modulo `p` on the
ring of integers (`Parameters.natCast_dvd_pow_sub_smul_placeOfInt_neg_pow_mul_complexConj`),
a purely host-field fact used downstream by the induced-prime Frobenius step.

The signed coordinates are those of `New.Parameters.frobElem` in
`grh/src/New/Derivatives/Field/PrimeDecomposition.lean` of lsernau/grh-lean at `72fead1`.
The signed Frobenius congruence is adapted from the step underlying
`New.Data.inducedPlace_neg_pow_mul_of_odd` in `New/UpperBound/Divisibility/MarkedPrimes.lean`
of the same project (Apache 2.0, Copyright 2026 Anthropic, PBC).
For the arithmetic Frobenius and the cyclotomic splitting law, see Neukirch,
*Algebraic Number Theory*, Chapter I, §§9–10.
-/

public section

open NumberField NumberField.IsCMField Ideal IsCyclotomicExtension

namespace TauCeti.OneSidedBound.Parameters

/-- Arithmetic Frobenius away from the base discriminant acts on the quadratic generator
by the quadratic character. -/
theorem isArithFrobAt_apply_baseRoot (P : Parameters) (s : ℕ) {p : ℕ} [Fact p.Prime]
    (hp : p ≠ P.d) (Q : Ideal (𝓞 (P.hostField s)))
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {σ : P.hostField s ≃ₐ[ℚ] P.hostField s}
    (hσ : IsArithFrobAt ℤ σ Q) :
    σ (algebraMap P.baseField (P.hostField s) P.baseRoot) =
      legendreSym P.d p • algebraMap P.baseField (P.hostField s) P.baseRoot := by
  have hsq : (algebraMap P.baseField (P.hostField s) P.baseRoot) ^ 2 =
      algebraMap ℤ (P.hostField s) (-(P.d : ℤ)) := by
    rw [← map_pow, P.baseRoot_sq]
    simp
  have h₈ := P.d_mod_eight
  have h₄ : P.d % 4 = 3 := by omega
  rcases eq_or_ne p 2 with rfl | hodd
  · have : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by
      simpa using ‹Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)})›
    have hχ := P.legendreSym_eq_one_of_dvd_q₁ (n := 2) (P.two_dvd_q₀.trans (P.q₀_dvd_q₁ s))
    rw [hχ, one_zsmul]
    -- The signed discriminant is `1` modulo `8`, so the dyadic Frobenius fixes the root.
    simpa only [ite_eq_left (show -(P.d : ℤ) % 8 = 1 by omega)] using
      isArithFrobAt_apply_sqrt_two hsq (by omega) Q hσ
  · have hdvd : ¬ (p : ℤ) ∣ -(P.d : ℤ) := by
      rw [dvd_neg, Int.natCast_dvd_natCast]
      exact fun h ↦ hp ((P.prime_d.dvd_iff_eq (Fact.out : p.Prime).ne_one).mp h).symm
    rw [NumberField.isArithFrobAt_apply_sqrt hodd hdvd hsq Q hσ,
      ← Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three h₄,
      Multiquadratic.legendreSym_oddPrimeDiscriminant_eq_legendreSym (by omega) hodd]

-- The sign in the relative label cancels the inversion from complex conjugation.
private theorem autEquivPow_symm_placeOfInt_mul_complexConj_pow_apply_hostRoot
    (P : Parameters) (s p : ℕ) (ε : ℤ)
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
    exact autEquivPow_symm_apply_eq_zpow (P.irreducible_cyclotomic_baseField s) hv hζ.pow_eq_one
  -- Use the local names to match the evaluation identities without unfolding the host.
  change (τ.restrictScalars ℚ * c ^ (if ε = 1 then (0 : ℕ) else 1)) ζ = ζ ^ p
  have hcζ : c ζ = ζ⁻¹ := complexConj_eq_inv_of_pow_eq_one (NeZero.ne _) hζ.pow_eq_one
  rcases hε with h | h
  · simp [h, hτζ]
  · simp [h, hcζ, hτζ, AlgEquiv.mul_apply]

/-- At a rational prime `p` not dividing the host level or `d`, arithmetic Frobenius is the
relative automorphism at the label `χ(p) * p`, composed with complex conjugation exactly
when the quadratic character `χ(p) = (p/d)` is negative. -/
theorem isArithFrobAt_eq_autEquivPow_symm_placeOfInt_mul_complexConj_pow
    (P : Parameters) (s : ℕ) {p : ℕ} [Fact p.Prime]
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
  have hζσ := hσ.apply_eq_pow_of_pow_eq_one_of_liesOver_int hζ.pow_eq_one hpq Q
  let ρ := τ.restrictScalars ℚ * c ^ (if ε = 1 then (0 : ℕ) else 1)
  apply hζ.algEquiv_eq_of_restrictNormal_eq_of_apply_eq (L := P.baseField) (τ := ρ)
  · apply AlgEquiv.coe_toAlgHom_injective
    refine IntermediateField.algHom_ext_of_eq_adjoin ℚ P.baseField_eq_adjoin ?_
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    apply (algebraMap P.baseField E).injective
    rw [AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictNormal_commutes]
    have hroot : (⟨_, P.baseField_eq_adjoin.ge (IntermediateField.subset_adjoin _ _ hx)⟩ :
        P.baseField) = P.baseRoot := Subtype.ext P.coe_baseRoot.symm
    rw [hroot, P.isArithFrobAt_apply_baseRoot s hpd Q hσ]
    -- Fold the host abbreviation so `simp` matches the scalar commutation rule for `τ`.
    change ε • algebraMap P.baseField E P.baseRoot = ρ (algebraMap P.baseField E P.baseRoot)
    rcases hε with h₁ | h₁
    · simp [ρ, h₁]
    · have hc : c (algebraMap P.baseField E P.baseRoot) =
          -(algebraMap P.baseField E P.baseRoot) := by
        simp [c]
      simp [ρ, h₁, hc]
  · exact hζσ.trans (P.autEquivPow_symm_placeOfInt_mul_complexConj_pow_apply_hostRoot s p ε
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpq) hε).symm

/-- At a prime `p` inert in the quadratic base and an odd exponent `e`, the signed Frobenius
automorphism attached to `u(-p ^ e)` composed with complex conjugation acts as the `p ^ e`-th
power modulo `p` on `𝓞 (P.hostField s)`. -/
theorem natCast_dvd_pow_sub_smul_placeOfInt_neg_pow_mul_complexConj (P : Parameters) (s : ℕ)
    {p : ℕ}
    [Fact p.Prime] (hp : legendreSym P.d p = -1) {e : ℕ} (he : Odd e)
    (z : 𝓞 (P.hostField s)) :
    let g := (autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm
      (P.placeOfInt s (-((p : ℤ) ^ e)))
    (p : 𝓞 (P.hostField s)) ∣ z ^ p ^ e -
      ((g.restrictScalars ℚ * (complexConj (P.hostField s)).restrictScalars ℚ) • z) := by
  intro g
  have hunit : IsUnit ((-((p : ℤ) ^ e) : ℤ) : ZMod P.q₀) := by
    push_cast
    exact ((P.isUnit_natCast_of_legendreSym_ne_one Fact.out (by rw [hp]; decide)).pow e).neg
  have hroot : g (P.hostRoot s) = (P.hostRoot s ^ (p ^ e))⁻¹ := by
    have h := P.autEquivPow_symm_placeOfInt_apply s (P.irreducible_cyclotomic_baseField s)
      (a := -((p : ℤ) ^ e)) (P.isPrimitiveRoot_hostRoot s).pow_eq_one
    rw [ite_eq_left hunit, zpow_neg, ← Nat.cast_pow, zpow_natCast] at h
    exact h
  exact (P.isPrimitiveRoot_hostRoot s).natCast_dvd_pow_sub_smul_complexConj_of_inert
    (P.inertiaDeg_span_natCast_baseField_of_legendreSym_eq_neg_one hp) he g hroot z

end TauCeti.OneSidedBound.Parameters
