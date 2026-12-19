/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.TameModulus
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Nonempty

/-!
# The twist modulus of admissible data and tameness of twisted lift characters

Let `D` be admissible data with host field `E = P.hostField (22 * D.e)` and auxiliary level
factor `D.auxiliaryLevelFactor` dividing `D.p₀ * D.p₁`. For a twist `ξ` at level `D.p₀ * D.p₁ * D.N`
and an exponent `c : ℕ`, the *twist modulus* is the ideal
`D.twistModulus ξ c := span {D.auxiliaryLevelFactor} ^ c * ∏ w ∈ ξ.modulus, w.asIdeal`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.twistModulus`: the ideal
  `span {D.auxiliaryLevelFactor} ^ c * ∏ w ∈ ξ.modulus, w.asIdeal`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.twistModulus_def`, `twistModulus_zero`,
  `twistModulus_one`, `twistModulus_ne_top`: defining formula, boundary values, and properness
  for `c ≠ 0`.
* `TauCeti.OneSidedBound.AdmissibleData.disjoint_auxiliaryPrimePlaces_modulus`: the auxiliary
  places of `D` are disjoint from the modulus of `ξ`.
* `TauCeti.OneSidedBound.AdmissibleData.twistModulus_le_asIdeal_iff`: for `c ≠ 0`, the primes
  dividing `D.twistModulus ξ c` are precisely `D.auxiliaryPrimePlaces ∪ ξ.modulus`.
* `TauCeti.OneSidedBound.AdmissibleData.modulusNorm_mul_auxiliaryLevel_pow_mem_twistModulus`:
  the rational integer `ξ.modulusNorm * (D.p₀ * D.p₁) ^ c` lies in `D.twistModulus ξ c`.
* `TauCeti.OneSidedBound.AdmissibleData.isTameFor_twistModulus_of_hasWeightTamePart`: if `1 ≤ m`
  and `ν` has weight `γ` and tame part `ψ * ξ.toTameCharacter.residueCharacterAt` on
  `D.auxiliaryPrimePlaces ∪ ξ.modulus` with `ψ w ≠ 1 ↔ w ∈ D.auxiliaryPrimePlaces`, then `ν` is
  tame for `D.twistModulus ξ c` for every `c ≠ 0`.
* `TauCeti.OneSidedBound.AdmissibleData.isTameFor_twistModulus_of_chainTamePart`: specialization
  to the lift tame part `D.chainTamePart ξ j` for `1 ≤ j ≤ 2 ^ D.e`.

## Provenance

Adapted from `New.Data.places_twistModulus`, `New.Data.isTameFor_of_hasWeight`, and
`New.Data.isTameFor_twistedChiMPow` in `src/New/OneLift/ComparisonOperator/ExchangeData.lean`,
and `New.Data.normQ_mul_M_pow_mem_modulus` in
`src/New/OneLift/ComparisonOperator/FirstFactors.lean`, of `grh-lean`
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC). Here the modulus and tameness theorems are stated directly for `MFoldTwist` and
`TauCeti.CMType.IsTameFor` at arbitrary multiplicity `m`.
-/

public section
noncomputable section

open Ideal IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]

/-- The twist modulus `𝔪_c(ξ)` of admissible data `D`, a twist `ξ` at level `D.p₀ * D.p₁ * D.N`,
and an exponent `c : ℕ`: the `c`-th power of the auxiliary level ideal times the product of the
prime ideals in `ξ.modulus`. -/
def twistModulus {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : ℕ) : Ideal (𝓞 E) :=
  span {D.auxiliaryLevelFactor} ^ c * ∏ w ∈ ξ.modulus, w.asIdeal

/-- Defining formula for `twistModulus`. -/
theorem twistModulus_def {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : ℕ) :
    D.twistModulus ξ c = span {D.auxiliaryLevelFactor} ^ c * ∏ w ∈ ξ.modulus, w.asIdeal :=
  (rfl)

/-- At exponent `0`, the twist modulus is the product of the prime ideals in `ξ.modulus`. -/
@[simp] theorem twistModulus_zero {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.twistModulus ξ 0 = ∏ w ∈ ξ.modulus, w.asIdeal := by
  simp [twistModulus_def]

/-- For the trivial twist, the twist modulus is the `c`-th power of the auxiliary level ideal. -/
@[simp] theorem twistModulus_one {m : ℕ} (c : ℕ) :
    D.twistModulus (1 : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) c =
      span {D.auxiliaryLevelFactor} ^ c := by
  simp [twistModulus_def]

/-- The auxiliary places of `D` are disjoint from the modulus of any twist at level
`D.p₀ * D.p₁ * D.N`. -/
theorem disjoint_auxiliaryPrimePlaces_modulus {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    Disjoint D.auxiliaryPrimePlaces ξ.modulus := by
  rw [Finset.disjoint_left]
  intro w hw_aux hw_mod
  have hcop : w.asIdeal.absNorm.Coprime (D.p₀ * D.p₁ * D.N) :=
    (ξ.allowedAt_iff _).mp ((ξ.allowedAt_iff_coprime _).mpr ξ.coprime_modulusNorm_level) w hw_mod
  rcases D.absNorm_eq_p₀_or_eq_p₁_of_auxiliaryLevelFactor_mem
      (D.mem_auxiliaryPrimePlaces_iff.mp hw_aux) with h | h
  · rw [h] at hcop
    exact D.prime_p₀.ne_one (Nat.dvd_one.mp
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_left (dvd_mul_right D.p₀ D.p₁) D.N)))
  · rw [h] at hcop
    exact D.prime_p₁.ne_one (Nat.dvd_one.mp
      (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (dvd_mul_of_dvd_left (dvd_mul_left D.p₁ D.p₀) D.N)))

/-- For `c ≠ 0`, the prime ideals dividing `D.twistModulus ξ c` are precisely the auxiliary
places of `D` together with the places in `ξ.modulus`. -/
theorem twistModulus_le_asIdeal_iff [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {c : ℕ} (hc : c ≠ 0)
    (w : HeightOneSpectrum (𝓞 E)) :
    D.twistModulus ξ c ≤ w.asIdeal ↔ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus := by
  rw [twistModulus_def, w.isPrime.mul_le, w.isPrime.pow_le_iff hc, span_singleton_le_iff_mem,
    ← D.mem_auxiliaryPrimePlaces_iff, HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff,
    Finset.mem_union]

/-- For `c ≠ 0`, the twist modulus is a proper ideal of `𝓞 E`. -/
theorem twistModulus_ne_top {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {c : ℕ}
    (hc : c ≠ 0) : D.twistModulus ξ c ≠ ⊤ := by
  classical
  obtain ⟨w, hw⟩ := D.auxiliaryPrimePlaces_nonempty
  intro htop
  have hle : D.twistModulus ξ c ≤ w.asIdeal :=
    (D.twistModulus_le_asIdeal_iff ξ hc w).mpr (Finset.mem_union_left _ hw)
  rw [htop] at hle
  exact w.isPrime.ne_top (top_le_iff.mp hle)

/-- The rational integer `ξ.modulusNorm * (D.p₀ * D.p₁) ^ c` lies in `D.twistModulus ξ c`. -/
theorem modulusNorm_mul_auxiliaryLevel_pow_mem_twistModulus {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : ℕ) :
    ((ξ.modulusNorm * (D.p₀ * D.p₁) ^ c : ℕ) : 𝓞 E) ∈ D.twistModulus ξ c := by
  have hM : ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) ∈ span {D.auxiliaryLevelFactor} :=
    mem_span_singleton.mpr ⟨_, by rw [Nat.cast_mul, ← D.auxiliaryLevelFactor_mul]⟩
  have hMc : (((D.p₀ * D.p₁) ^ c : ℕ) : 𝓞 E) ∈ span {D.auxiliaryLevelFactor} ^ c := by
    simpa only [Nat.cast_pow] using Ideal.pow_mem_pow hM c
  have hQ : (ξ.modulusNorm : 𝓞 E) ∈ ∏ w ∈ ξ.modulus, w.asIdeal := by
    rw [ξ.modulusNorm_def, Nat.cast_prod]
    exact Ideal.prod_mem_prod fun w _ ↦ Ideal.absNorm_mem w.asIdeal
  rw [twistModulus_def, Nat.cast_mul, mul_comm (ξ.modulusNorm : 𝓞 E)]
  exact Ideal.mul_mem_mul hMc hQ

/-- If `1 ≤ m`, `c ≠ 0`, and `ν` has weight `γ` and tame part
`ψ * ξ.toTameCharacter.residueCharacterAt` on `D.auxiliaryPrimePlaces ∪ ξ.modulus` with `ψ`
nontrivial precisely on `D.auxiliaryPrimePlaces`, then `ν` is tame for `D.twistModulus ξ c` with
respect to every CM type `Φ` of `E`. -/
theorem isTameFor_twistModulus_of_hasWeightTamePart [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (Φ : CMType E) {m : ℕ} (hm : 1 ≤ m) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {c : ℕ}
    (hc : c ≠ 0)
    {ν : MonoidHom.ker
      (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle}
    {γ : InfinitePlace E → ℤ}
    {ψ : (w : HeightOneSpectrum (𝓞 E)) →
      (IsLocalRing.ResidueField (w.adicCompletionIntegers E))ˣ →* Circle}
    (hν : Φ.HasWeightTamePart γ
      (fun w : (D.auxiliaryPrimePlaces ∪ ξ.modulus : Finset (HeightOneSpectrum (𝓞 E))) ↦
        ψ w.val * ξ.toTameCharacter.residueCharacterAt w.val) ν)
    (hψ : ∀ w : HeightOneSpectrum (𝓞 E), ψ w ≠ 1 ↔ w ∈ D.auxiliaryPrimePlaces) :
    Φ.IsTameFor (D.twistModulus ξ c) ν γ
      (tamePartCharacter (D.twistModulus ξ c)
        (fun w hw ↦ (D.twistModulus_le_asIdeal_iff ξ hc w).mpr hw)
        (fun w : (D.auxiliaryPrimePlaces ∪ ξ.modulus : Finset (HeightOneSpectrum (𝓞 E))) ↦
          ψ w.val * ξ.toTameCharacter.residueCharacterAt w.val)) := by
  refine hν.isTameFor (fun w ↦ ?_) (fun w ↦ (D.twistModulus_le_asIdeal_iff ξ hc w).symm)
    (D.twistModulus_ne_top ξ hc)
  have hdisj := D.disjoint_auxiliaryPrimePlaces_modulus ξ
  rcases Finset.mem_union.mp w.property with hw_aux | hw_mod
  · have hnot : w.val ∉ ξ.modulus := Finset.disjoint_left.mp hdisj hw_aux
    rw [ξ.toTameCharacter.residueCharacterAt_of_notMem hnot, mul_one]
    exact (hψ w.val).mpr hw_aux
  · have hnot : w.val ∉ D.auxiliaryPrimePlaces := Finset.disjoint_right.mp hdisj hw_mod
    have hψ1 : ψ w.val = 1 := not_not.mp (mt (hψ w.val).mp hnot)
    rw [hψ1, one_mul, ξ.toTameCharacter.residueCharacterAt_of_mem hw_mod]
    have hne := (NormOneTameCharacter.isMFoldTwist_iff.mp ξ.isMFoldTwist).2 ⟨w.val, hw_mod⟩ 1
      (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩)
    simpa only [pow_one] using hne

/-- For `1 ≤ j ≤ 2 ^ D.e` and `c ≠ 0`, any character `ν` with weight `γ` and tame part
`D.chainTamePart ξ j` on `D.auxiliaryPrimePlaces ∪ ξ.modulus` is tame for `D.twistModulus ξ c`
with respect to every CM type `Φ` of `E`. -/
theorem isTameFor_twistModulus_of_chainTamePart [DecidableEq (HeightOneSpectrum (𝓞 E))]
    (Φ : CMType E) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) {j : ℕ} (hj₁ : 1 ≤ j)
    (hj₂ : j ≤ 2 ^ D.e) {c : ℕ} (hc : c ≠ 0)
    {ν : MonoidHom.ker
      (ContinuousMonoidHom.toMonoidHom (ideleNormMap (maximalRealSubfield E) E)) →ₜ* Circle}
    {γ : InfinitePlace E → ℤ}
    (hν : Φ.HasWeightTamePart γ
      (fun w : (D.auxiliaryPrimePlaces ∪ ξ.modulus : Finset (HeightOneSpectrum (𝓞 E))) ↦
        D.chainTamePart ξ j w.val) ν) :
    Φ.IsTameFor (D.twistModulus ξ c) ν γ
      (tamePartCharacter (D.twistModulus ξ c)
        (fun w hw ↦ (D.twistModulus_le_asIdeal_iff ξ hc w).mpr hw)
        (fun w : (D.auxiliaryPrimePlaces ∪ ξ.modulus : Finset (HeightOneSpectrum (𝓞 E))) ↦
          D.chainTamePart ξ j w.val)) := by
  refine hν.isTameFor (fun w ↦ ?_) (fun w ↦ (D.twistModulus_le_asIdeal_iff ξ hc w).symm)
    (D.twistModulus_ne_top ξ hc)
  have hdisj := D.disjoint_auxiliaryPrimePlaces_modulus ξ
  rcases Finset.mem_union.mp w.property with hw_aux | hw_mod
  · have hnot : w.val ∉ ξ.modulus := Finset.disjoint_left.mp hdisj hw_aux
    rw [chainTamePart_def, ξ.toTameCharacter.residueCharacterAt_of_notMem hnot, one_pow, mul_one,
      D.completedAuxiliaryResidueChar_pow_ne_one_iff w.val j]
    refine ⟨hw_aux, fun hd ↦ ?_⟩
    have hq : 8 * 2 ^ D.e < P.q₂ (22 * D.e) := P.eight_mul_two_pow_lt_q₂ (by omega)
    have hle := Nat.le_of_dvd hj₁ hd
    omega
  · have hnot : w.val ∉ D.auxiliaryPrimePlaces := Finset.disjoint_right.mp hdisj hw_mod
    rw [chainTamePart_def, D.completedAuxiliaryResidueChar_of_notMem hnot, one_pow, one_mul]
    exact (ξ.mem_modulus_iff_residueCharacterAt_pow_ne_one w.val
      (Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩)).mp hw_mod

end TauCeti.OneSidedBound.AdmissibleData
