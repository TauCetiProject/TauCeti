/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.ModulusIdeal
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.TameModulus
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Nonempty
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# The twist modulus of admissible data and tameness of twisted lift characters

Let `D` be admissible data with host field `E = P.hostField (22 * D.e)` and auxiliary level
factor `D.auxiliaryLevelFactor` dividing `D.p₀ * D.p₁`. For a twist `ξ` at level `D.p₀ * D.p₁ * D.N`
and an exponent `c : ℕ`, the *twist modulus* is the ideal
`D.twistModulus ξ c := span {D.auxiliaryLevelFactor} ^ c * ξ.modulusIdeal`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.twistModulus`: the ideal
  `span {D.auxiliaryLevelFactor} ^ c * ξ.modulusIdeal`.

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
and an exponent `c : ℕ`: the `c`-th power of the auxiliary level ideal times `ξ.modulusIdeal`. -/
def twistModulus {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : ℕ) : Ideal (𝓞 E) :=
  span {D.auxiliaryLevelFactor} ^ c * ξ.modulusIdeal

/-- Defining formula for `twistModulus`. -/
theorem twistModulus_def {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : ℕ) :
    D.twistModulus ξ c = span {D.auxiliaryLevelFactor} ^ c * ξ.modulusIdeal :=
  (rfl)

/-- At exponent `0`, the twist modulus is `ξ.modulusIdeal`. -/
@[simp] theorem twistModulus_zero {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.twistModulus ξ 0 = ξ.modulusIdeal := by
  simp [twistModulus_def]

/-- For the trivial twist, the twist modulus is the `c`-th power of the auxiliary level ideal. -/
@[simp] theorem twistModulus_one {m : ℕ} (c : ℕ) :
    D.twistModulus (1 : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) c =
      span {D.auxiliaryLevelFactor} ^ c := by
  simp [twistModulus_def]

/-- The auxiliary places of `D` are disjoint from the modulus of any twist at level
`D.p₀ * D.p₁ * D.N`. -/
@[simp] theorem disjoint_auxiliaryPrimePlaces_modulus {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    Disjoint D.auxiliaryPrimePlaces ξ.modulus := by
  have hsep := (ξ.modulus.disjoint_setOf_natCast_mem_of_coprime_prod_absNorm
    (ξ.modulusNorm_def ▸ ξ.coprime_modulusNorm_level)).symm
  rw [← Finset.disjoint_coe]
  refine hsep.mono_left fun w hw ↦ ?_
  simpa only [Set.mem_ofPred_eq, Nat.cast_mul] using
    w.asIdeal.mul_mem_right _ (D.natCast_mem_of_mem_auxiliaryPrimePlaces hw)

/-- For `c ≠ 0`, the prime ideals dividing `D.twistModulus ξ c` are precisely the auxiliary
places of `D` together with the places in `ξ.modulus`. -/
@[simp] theorem twistModulus_le_asIdeal_iff [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {c : ℕ} (hc : c ≠ 0)
    (w : HeightOneSpectrum (𝓞 E)) :
    D.twistModulus ξ c ≤ w.asIdeal ↔ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus := by
  rw [twistModulus_def, ξ.modulusIdeal_eq_prod, w.isPrime.mul_le, w.isPrime.pow_le_iff hc,
    span_singleton_le_iff_mem, ← D.mem_auxiliaryPrimePlaces_iff,
    HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff, Finset.mem_union]

/-- For `c ≠ 0`, the twist modulus is a proper ideal of `𝓞 E`. -/
@[simp] theorem twistModulus_ne_top {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {c : ℕ}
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
  have hQ : (ξ.modulusNorm : 𝓞 E) ∈ ξ.modulusIdeal := by
    rw [← ξ.absNorm_modulusIdeal]
    exact Ideal.absNorm_mem _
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
  have hj₀ : 0 < j := Nat.pos_of_ne_zero (by omega)
  have hj1 : j * 1 ≤ 2 ^ D.e := by simpa using hj₂
  have hfun : ∀ w : HeightOneSpectrum (𝓞 E),
      D.completedAuxiliaryResidueChar w ^ j *
        (ξ.pow j hj₀ hj1).toTameCharacter.residueCharacterAt w =
      D.chainTamePart ξ j w := fun w ↦ by simp [chainTamePart_def]
  have hν' : Φ.HasWeightTamePart γ
      (fun w : (D.auxiliaryPrimePlaces ∪ (ξ.pow j hj₀ hj1).modulus :
          Finset (HeightOneSpectrum (𝓞 E))) ↦
        D.completedAuxiliaryResidueChar w.val ^ j *
          (ξ.pow j hj₀ hj1).toTameCharacter.residueCharacterAt w.val) ν := by
    simp_rw [hfun]
    generalize hS : (ξ.pow j hj₀ hj1).modulus = S
    have hS' : S = ξ.modulus := hS ▸ MFoldTwist.modulus_pow ξ j hj₀ hj1
    subst hS'
    exact hν
  have h := D.isTameFor_twistModulus_of_hasWeightTamePart Φ le_rfl (ξ.pow j hj₀ hj1) hc hν'
    (fun w ↦ by
      rw [D.completedAuxiliaryResidueChar_pow_ne_one_iff]
      refine ⟨fun h ↦ h.1, fun hw ↦ ⟨hw, fun hd ↦ ?_⟩⟩
      have hq : 8 * 2 ^ D.e < P.q₂ (22 * D.e) := P.eight_mul_two_pow_lt_q₂ (by omega)
      have hle := Nat.le_of_dvd hj₀ hd
      omega)
  simp_rw [hfun] at h
  have hcongr : ∀ {I₁ I₂ : Ideal (𝓞 E)} (_ : I₁ = I₂)
      {S₁ S₂ : Finset (HeightOneSpectrum (𝓞 E))} (_ : S₁ = S₂)
      {h₁ : ∀ w ∈ S₁, I₁ ≤ w.asIdeal} {h₂ : ∀ w ∈ S₂, I₂ ≤ w.asIdeal},
      Φ.IsTameFor I₁ ν γ (tamePartCharacter I₁ h₁ fun w ↦ D.chainTamePart ξ j w.val) →
      Φ.IsTameFor I₂ ν γ (tamePartCharacter I₂ h₂ fun w ↦ D.chainTamePart ξ j w.val) := by
    rintro _ _ rfl _ _ rfl _ _ ht; exact ht
  have hI : D.twistModulus (ξ.pow j hj₀ hj1) c = D.twistModulus ξ c := by simp [twistModulus_def]
  exact hcongr hI (by simp) h

end TauCeti.OneSidedBound.AdmissibleData
