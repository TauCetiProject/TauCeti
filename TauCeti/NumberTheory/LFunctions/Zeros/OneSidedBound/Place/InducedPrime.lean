/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Galois
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Host
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.OfInt
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
public import TauCeti.RingTheory.DedekindDomain.HeightOneSpectrumAction
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FrobeniusOrbit
import TauCeti.NumberTheory.NumberField.Cyclotomic.InertCongruence
import TauCeti.RingTheory.Frobenius

/-!
# Induced primes of cyclotomic place labels

A `p`-adic embedding of `ℂ` gives a prime of the host at each cyclotomic place label.
At an inert prime, multiplication of a label by the class of `−p^j`, for odd `j`,
gives the complex conjugate of its induced prime (which may coincide with the original).
This relation is an input to the full-mark argument for separating collisions.
Conversely, two labels induce the same or conjugate primes only if they differ by a power of the
class of `−p` (`TauCeti.OneSidedBound.Parameters.hostPadicPrime_eq_or_conjPlace_iff`). So the labels
inducing a marked prime or its conjugate form one orbit under multiplication by that class, which is
how `TauCeti.OneSidedBound.AdmissibleData.IsMarked.notMem_bPlaces` shows that they avoid the
`b`-places.

The induced prime and the signed partner relation are those of `New.Data.inducedPlace`,
`New.Data.inducedPlace_neg_pow_mul_of_odd` and `New.Data.IsExceptional.hasExceptionalOrbits` in
`New/UpperBound/Divisibility/MarkedPrimes.lean` of lsernau/grh-lean at `72fead1`.
The characterization of labels inducing the same or conjugate primes is adapted from
`New.Data.inducedPlace_eq_or_star_iff` in the same file (`grh/src/` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public noncomputable section

open NumberField NumberField.IsCMField IsCyclotomicExtension IsDedekindDomain.HeightOneSpectrum
open scoped NumberField Pointwise

namespace TauCeti.OneSidedBound.Parameters

variable {F : Type*} [NormedDivisionRing F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- The prime above `p` obtained by composing the host embedding of `u` with `ι`. -/
def hostPadicPrime (P : Parameters) (s p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (ι : ℂ →+* F) (u : (ZMod (P.q₁ s))ˣ) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 (P.hostField s)) :=
  (ι.comp (P.hostEmbedding s u).toRingHom).padicPrime p

/-- The induced prime is the prime of the composite embedding into the p-adic field. -/
theorem hostPadicPrime_def (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    (u : (ZMod (P.q₁ s))ˣ) :
    P.hostPadicPrime s p ι u = (ι.comp (P.hostEmbedding s u).toRingHom).padicPrime p := by
  rfl

/-- An integer belongs to the induced prime precisely when its image has norm less than one. -/
theorem mem_hostPadicPrime_iff (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    (u : (ZMod (P.q₁ s))ˣ) {z : 𝓞 (P.hostField s)} :
    z ∈ (P.hostPadicPrime s p ι u).asIdeal ↔ ‖ι (P.hostEmbedding s u z)‖ < 1 := by
  simp only [hostPadicPrime_def, RingHom.mem_padicPrime_iff, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- The induced prime contains `p`. -/
theorem natCast_mem_hostPadicPrime (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    (u : (ZMod (P.q₁ s))ˣ) : (p : 𝓞 (P.hostField s)) ∈ (P.hostPadicPrime s p ι u).asIdeal := by
  rw [hostPadicPrime_def]
  exact (ι.comp (P.hostEmbedding s u).toRingHom).natCast_p_mem_padicPrime p

/-- The induced prime lies over the ideal `(p)` of `ℤ`. -/
instance liesOver_hostPadicPrime (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    (u : (ZMod (P.q₁ s))ˣ) :
    (P.hostPadicPrime s p ι u).asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  rw [hostPadicPrime_def]
  infer_instance

/-- Multiplying a label by `v` moves the induced prime by the inverse of the automorphism of the
host attached to `v`. -/
theorem asIdeal_hostPadicPrime_mul (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    (u v : (ZMod (P.q₁ s))ˣ) :
    (P.hostPadicPrime s p ι (u * v)).asIdeal =
      ((autEquivPow (P.hostField s) (P.irreducible_cyclotomic_baseField s)).symm v)⁻¹ •
        (P.hostPadicPrime s p ι u).asIdeal := by
  ext z
  rw [Ideal.mem_inv_pointwise_smul_iff, mem_hostPadicPrime_iff]
  simp only [mem_hostPadicPrime_iff, P.hostEmbedding_apply, map_mul, AlgEquiv.mul_apply,
    RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_smul_eq_apply]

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

/-- At a prime inert in the base, signed multiplication of the label by `−p^j`, with `j` odd,
induces the complex conjugate prime. Inertness is expressed by the Legendre symbol `−1`;
it also forces `p` to be prime to the cyclotomic level. -/
theorem hostPadicPrime_mul_placeOfInt_neg_pow_of_odd (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    (u : (ZMod (P.q₁ s))ˣ) (hp : legendreSym P.d p = -1) {j : ℕ} (hj : Odd j) :
    P.hostPadicPrime s p ι (u * P.placeOfInt s (-((p ^ j : ℕ) : ℤ))) =
      (complexConj (P.hostField s)).restrictScalars ℚ • P.hostPadicPrime s p ι u := by
  let E := P.hostField s
  let a : ℤ := -((p : ℤ) ^ j)
  let σ := (autEquivPow E (P.irreducible_cyclotomic_baseField s)).symm (P.placeOfInt s a)
  let c := (complexConj E).restrictScalars ℚ
  let Q := (P.hostPadicPrime s p ι u).asIdeal
  -- The Frobenius congruence makes the signed step followed by conjugation preserve `Q`.
  have hpQ : (p : 𝓞 E) ∈ Q := P.natCast_mem_hostPadicPrime s ι u
  have hstable : (σ.restrictScalars ℚ * c) • Q = Q := by
    apply MulAction.mem_stabilizer_iff.mp
    apply Ideal.mem_stabilizer_of_forall_smul_sub_pow_mem (q := p ^ j)
    intro z
    have hdiv := P.natCast_dvd_pow_sub_smul_placeOfInt_neg_pow_mul_complexConj s hp hj z
    simpa only [neg_sub] using Q.neg_mem (Ideal.mem_of_dvd Q hdiv hpQ)
  have hpartner : σ⁻¹ • Q = c • Q := by
    rw [inv_smul_eq_iff, ← AlgEquiv.restrictScalars_smul_ideal (R := ℚ) σ, ← mul_smul, hstable]
  apply asIdeal_injective
  rw [asIdeal_smul, show (-((p ^ j : ℕ) : ℤ)) = a by simp [a]]
  -- Fold the signed integer into `a`, restricted conjugation into `c`, and the ideal into `Q`
  -- to use the equality `hpartner` proved for these abbreviations.
  change (P.hostPadicPrime s p ι (u * P.placeOfInt s a)).asIdeal = c • Q
  rw [← hpartner, asIdeal_hostPadicPrime_mul]

/-- At a prime inert in the quadratic base, two cyclotomic labels induce the same prime or
conjugate primes if and only if they differ by a power of the signed label `u(-p)`. -/
theorem hostPadicPrime_eq_or_conjPlace_iff (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    (hp : legendreSym P.d p = -1) (σ τ : (ZMod (P.q₁ s))ˣ) :
    P.hostPadicPrime s p ι σ = P.hostPadicPrime s p ι τ ∨
      P.hostPadicPrime s p ι σ = (P.hostPadicPrime s p ι τ).conjPlace ↔
        ∃ i : ℕ, σ = P.placeOfInt s (-(p : ℤ)) ^ i * τ := by
  let E := P.hostField s
  let e := autEquivPow E (P.irreducible_cyclotomic_baseField s)
  let Q := (P.hostPadicPrime s p ι τ).asIdeal
  let v := InfinitePlace.mk (P.hostField s).val.toRingHom
  have hv : v.IsRamified ℚ := InfinitePlace.isRamified_of_isTotallyComplex ℚ v
  have hconj := congrArg asIdeal
    ((P.hostPadicPrime s p ι τ).conjPlace_eq_complexConjugationAt_smul v hv)
  rw [asIdeal_smul] at hconj
  have hshift : (P.hostPadicPrime s p ι σ).asIdeal = e.symm (τ / σ) • Q := by
    rw [← inv_div σ τ, map_inv, ← asIdeal_hostPadicPrime_mul, mul_div_cancel]
  have hiff := P.mem_zpowers_placeOfInt_neg_iff Q hp v hv (τ / σ)
  constructor
  · intro h
    have hmem : σ / τ ∈ Subgroup.zpowers (P.placeOfInt s (-(p : ℤ))) := by
      rw [← inv_div, Subgroup.inv_mem_iff]
      exact hiff.mpr (h.imp (fun h' ↦ hshift.symm.trans (congrArg asIdeal h'))
        (fun h' ↦ hshift.symm.trans ((congrArg asIdeal h').trans hconj)))
    obtain ⟨i, hi⟩ :=
      (isOfFinOrder_of_finite (P.placeOfInt s (-(p : ℤ)))).mem_powers_iff_mem_zpowers.mpr hmem
    exact ⟨i, div_eq_iff_eq_mul.mp hi.symm⟩
  · rintro ⟨i, rfl⟩
    have hmem : τ / (P.placeOfInt s (-(p : ℤ)) ^ i * τ) ∈
        Subgroup.zpowers (P.placeOfInt s (-(p : ℤ))) := by
      rw [← inv_div, Subgroup.inv_mem_iff, mul_div_cancel_right]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) i
    exact (hiff.mp hmem).imp (fun hQ ↦ asIdeal_injective (hshift.trans hQ))
      (fun hQ ↦ asIdeal_injective (hshift.trans (hQ.trans hconj.symm)))

/-- Signed multiplication of the label by `-p ^ e`, with `e` odd, carries the induced prime to its
complex conjugate, at a prime `p` inert in the base (Legendre symbol `-1`). This is the
generic-prime form of `hostPadicPrime_mul_placeOfInt_neg_pow_of_odd`, written through the
conjugate place `IsDedekindDomain.HeightOneSpectrum.conjPlace`. -/
theorem hostPadicPrime_placeOfInt_neg_pow_mul_eq_conjPlace (P : Parameters) (s : ℕ) (ι : ℂ →+* F)
    (u : (ZMod (P.q₁ s))ˣ) (hp : legendreSym P.d p = -1) {e : ℕ} (he : Odd e) :
    P.hostPadicPrime s p ι (P.placeOfInt s (-((p : ℤ) ^ e)) * u) =
      (P.hostPadicPrime s p ι u).conjPlace := by
  refine asIdeal_injective ?_
  rw [asIdeal_conjPlace, mul_comm (P.placeOfInt s (-((p : ℤ) ^ e))) u,
    show (-((p : ℤ) ^ e)) = -((p ^ e : ℕ) : ℤ) by push_cast; ring,
    P.hostPadicPrime_mul_placeOfInt_neg_pow_of_odd s ι u hp he, asIdeal_smul,
    AlgEquiv.restrictScalars_smul_ideal]

end TauCeti.OneSidedBound.Parameters
