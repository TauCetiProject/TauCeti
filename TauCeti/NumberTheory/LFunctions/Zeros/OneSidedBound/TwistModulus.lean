/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.LiftWeightCompatibility
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ConjFreeModulus
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.AutomorphicOfTame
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
* `TauCeti.OneSidedBound.AdmissibleData.reduceTwistModulus`: the reduction from the quotient by the
  twist modulus to the quotient by `span {D.auxiliaryLevelFactor} ^ c`.
* `TauCeti.OneSidedBound.AdmissibleData.gridRayModulus`: the grid modulus `ϖ ^ b · Q(ξ)` as a ray
  class modulus with empty infinite part.
* `TauCeti.OneSidedBound.AdmissibleData.liftChar`: the twisted lift character `μ_j⁰ ξ`, the
  untwisted lift character times the character of `ξ`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.twistModulus_def`, `twistModulus_zero`,
  `twistModulus_one`, `twistModulus_ne_top`: defining formula, boundary values, and properness
  for `c ≠ 0`.
* `TauCeti.OneSidedBound.AdmissibleData.gridRayModulus_finitePart`, `gridRayModulus_infinitePart`,
  `isConjFree_gridRayModulus`: finite and infinite parts and conjugation-freeness of
  `gridRayModulus`.
* `TauCeti.OneSidedBound.AdmissibleData.disjoint_auxiliaryPrimePlaces_modulus`: the auxiliary
  places of `D` are disjoint from the modulus of `ξ`.
* `TauCeti.OneSidedBound.AdmissibleData.disjoint_union_complexConj_auxiliaryPrimePlaces`: the
  auxiliary places together with the places of `ξ` contain no conjugate pair and no place fixed
  by conjugation; `conjPlace_ne_of_mem_union` is the same for two given places, and
  `conjPlace_notMem_disjUnion` for the disjoint union as a finite set.
* `TauCeti.OneSidedBound.AdmissibleData.extendTamePart_mul_extendTamePart_apply`: the product of
  `ω ^ j` and the residue characters of a tame character, each extended by `1`, at a given place.
* `TauCeti.OneSidedBound.AdmissibleData.twistModulus_le_asIdeal_iff` and
  `support_ofIdeal_twistModulus`: for `c ≠ 0`, the primes dividing `D.twistModulus ξ c` are
  precisely `D.auxiliaryPrimePlaces ∪ ξ.modulus`.
* `TauCeti.OneSidedBound.AdmissibleData.twistModulus_ne_bot`,
  `TauCeti.OneSidedBound.AdmissibleData.isConjFree_ofIdeal_twistModulus`: the twist modulus is
  nonzero, and the modulus with this finite part is conjugation-free.
* `TauCeti.OneSidedBound.AdmissibleData.modulusNorm_mul_auxiliaryLevel_pow_mem_twistModulus`:
  the rational integer `ξ.modulusNorm * (D.p₀ * D.p₁) ^ c` lies in `D.twistModulus ξ c`.
* `TauCeti.OneSidedBound.AdmissibleData.isTameFor_twistModulus_of_hasWeightTamePart`: if `1 ≤ m`
  and `ν` has weight `γ` and tame part `ψ * ξ.toTameCharacter.residueCharacterAt` on
  `D.auxiliaryPrimePlaces ∪ ξ.modulus` with `ψ w ≠ 1 ↔ w ∈ D.auxiliaryPrimePlaces`, then `ν` is
  tame for `D.twistModulus ξ c` for every `c ≠ 0`.
* `TauCeti.OneSidedBound.AdmissibleData.isTameFor_twistModulus_of_chainTamePart`: specialization
  to the lift tame part `D.chainTamePart ξ j` for `1 ≤ j ≤ 2 ^ D.e`.
* `TauCeti.OneSidedBound.AdmissibleData.hasWeightTamePart_liftChar`: `μ_j⁰ ξ` has weight `-κ_j`
  and tame part `ω ^ j` times the residue characters of `ξ`.
* `TauCeti.OneSidedBound.AdmissibleData.isTameFor_twistModulus_zpow_mul_chiM_pow_mul`: for
  `1 ≤ j ≤ 2 ^ D.e`, `(υ ^ (-Δ) χ_M) ^ j ξ ^ j` with `Δ = 2 (3 ^ e') ^ 8` is tame for
  `D.twistModulus ξ c` with weight `-j Δ` and tame part `D.chainTamePart ξ j`.

## Provenance

Adapted from `New.Data.places_twistModulus`, `New.Data.isTameFor_of_hasWeight`, and
`New.Data.isTameFor_twistedChiMPow` in `src/New/OneLift/ComparisonOperator/ExchangeData.lean`,
and `New.Data.normQ_mul_M_pow_mem_modulus` in
`src/New/OneLift/ComparisonOperator/FirstFactors.lean`, of `grh-lean`
(https://github.com/lsernau/grh-lean, revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic,
PBC). Here the modulus and tameness theorems are stated directly for `MFoldTwist` and
`TauCeti.CMType.IsTameFor` at arbitrary multiplicity `m`.

The twisted lift character `liftChar`, with `hasWeightTamePart_liftChar`, and
`disjoint_union_complexConj_auxiliaryPrimePlaces` are adapted from `New.Data.liftChar`,
`New.Data.liftTamePart` and `New.Data.hasWeight_liftChar` in
`src/New/Reduction/Data/LevelAndTwists.lean` and from `New.Data.levelPlaces` in
`src/New/UpperBound/Objects/Rows.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0),
which descends from `grh-lean`. There the twist is a tame character whose modulus avoids
`p₀ p₁ N`; here it is an `m`-fold twist at level `p₀ p₁ N`.
-/

public section
noncomputable section

open Ideal IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped NNReal Pointwise

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

section

variable [IsCMField (P.hostField (22 * D.e))]

/-- The twist modulus `𝔪_c(ξ)` of admissible data `D`, a twist `ξ` at level `D.p₀ * D.p₁ * D.N`,
and an exponent `c : ℕ`: the `c`-th power of the auxiliary level ideal times `ξ.modulusIdeal`. -/
def twistModulus {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : ℕ) : Ideal (𝓞 E) :=
  span {D.auxiliaryLevelFactor} ^ c * ξ.modulusIdeal

/-- Defining formula for `twistModulus`. -/
theorem twistModulus_def {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : ℕ) :
    D.twistModulus ξ c = span {D.auxiliaryLevelFactor} ^ c * ξ.modulusIdeal :=
  (rfl)

/-- Reduction from `𝓞 E ⧸ D.twistModulus ξ c` to the quotient
`𝓞 E ⧸ span {D.auxiliaryLevelFactor} ^ c` by its auxiliary factor. -/
def reduceTwistModulus {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : ℕ) :
    (𝓞 E ⧸ D.twistModulus ξ c) →+* (𝓞 E ⧸ span {D.auxiliaryLevelFactor} ^ c) :=
  Ideal.Quotient.factor (by rw [D.twistModulus_def]; exact Ideal.mul_le_left)

/-- `reduceTwistModulus` sends the residue class of `a` modulo `D.twistModulus ξ c` to its
residue class modulo `span {D.auxiliaryLevelFactor} ^ c`. -/
@[simp] theorem reduceTwistModulus_mk {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : ℕ)
    (a : 𝓞 E) :
    D.reduceTwistModulus ξ c (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ a :=
  Ideal.Quotient.factor_mk _ a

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

/-- The auxiliary places of `D` together with the places of a twist at level `p₀ p₁ N` contain no
conjugate pair and no place fixed by conjugation. -/
theorem disjoint_union_complexConj_auxiliaryPrimePlaces {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    Disjoint ((D.auxiliaryPrimePlaces : Set (HeightOneSpectrum (𝓞 E))) ∪ (ξ.modulus : Set _))
      (IsCMField.complexConj E •
        ((D.auxiliaryPrimePlaces : Set (HeightOneSpectrum (𝓞 E))) ∪ (ξ.modulus : Set _))) := by
  refine (NormOneTameCharacter.isMFoldTwist_iff.mp ξ.isMFoldTwist).1.disjoint_union_complexConj
    (fun w hw ↦ ?_) (Set.disjoint_left.mpr fun w hw hconj ↦ ?_)
  · rw [Nat.cast_mul]
    exact w.asIdeal.mul_mem_right _ (D.natCast_mem_of_mem_auxiliaryPrimePlaces hw)
  · obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.mp hconj
    exact D.conjPlace_notMem_auxiliaryPrimePlaces hv (by rwa [HeightOneSpectrum.conjPlace_eq_smul])

/-- No auxiliary place of `D` or place of a twist at level `p₀ p₁ N` is conjugate to an auxiliary
place of `D` or a place of the twist. -/
theorem conjPlace_ne_of_mem_union {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    {v w : HeightOneSpectrum (𝓞 E)}
    (hv : v ∈ (D.auxiliaryPrimePlaces : Set (HeightOneSpectrum (𝓞 E))) ∪ (ξ.modulus : Set _))
    (hw : w ∈ (D.auxiliaryPrimePlaces : Set (HeightOneSpectrum (𝓞 E))) ∪ (ξ.modulus : Set _)) :
    v.conjPlace ≠ w := fun h ↦
  HeightOneSpectrum.conjPlace_notMem_of_disjoint
    (D.disjoint_union_complexConj_auxiliaryPrimePlaces ξ) hv (h.symm ▸ hw)

/-- The places `ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus` are pairwise
non-conjugate. -/
theorem conjPlace_ne_columnFixingPlaces {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (i j : D.auxiliaryPrimePlaces ⊕ ξ.modulus) :
    (ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus i).conjPlace ≠
      ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus j :=
  D.conjPlace_ne_of_mem_union ξ
    (by cases i with | inl w => exact Or.inl w.prop | inr w => exact Or.inr w.prop)
    (by cases j with | inl w => exact Or.inl w.prop | inr w => exact Or.inr w.prop)

end

/-- The conjugate of a place in the disjoint union of the auxiliary places of `D` and the places of
a twist at level `p₀ p₁ N` is not in this union. -/
theorem conjPlace_notMem_disjUnion {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.auxiliaryPrimePlaces.disjUnion ξ.modulus
      (D.disjoint_auxiliaryPrimePlaces_modulus ξ)) :
    w.conjPlace ∉ D.auxiliaryPrimePlaces.disjUnion ξ.modulus
      (D.disjoint_auxiliaryPrimePlaces_modulus ξ) := fun h ↦
  D.conjPlace_ne_of_mem_union ξ (by simpa using hw) (by simpa using h) rfl

/-- On a finite set `S` of places, the product of `ω ^ j` and the residue characters of a tame
character `χ`, each extended by `1` to `S`, is `ω_w ^ j` times the residue character of `χ` at `w`;
here `ω_w = 1` off the auxiliary places and the residue character of `χ` is `1` off its modulus. -/
theorem extendTamePart_mul_extendTamePart_apply {Q S : Finset (HeightOneSpectrum (𝓞 E))}
    (χ : NormOneTameCharacter (maximalRealSubfield E) E Q) (j : ℕ) (w : S) :
    (CMType.extendTamePart (S := S)
        (fun v : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar v ^ j) *
      CMType.extendTamePart (S := S) χ.residueCharacter) w =
      D.completedAuxiliaryResidueChar w.val ^ j * χ.residueCharacterAt w.val := by
  rw [Pi.mul_apply]
  congr 1
  · by_cases hw : w.val ∈ D.auxiliaryPrimePlaces
    · rw [CMType.extendTamePart_of_mem w hw]
    · rw [CMType.extendTamePart_of_notMem w hw, D.completedAuxiliaryResidueChar_of_notMem hw,
        one_pow]
  · by_cases hw : w.val ∈ Q <;> simp [hw]

variable [IsCMField (P.hostField (22 * D.e))]

/-- For `c ≠ 0`, the prime ideals dividing `D.twistModulus ξ c` are precisely the auxiliary
places of `D` together with the places in `ξ.modulus`. -/
@[simp] theorem twistModulus_le_asIdeal_iff [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {c : ℕ} (hc : c ≠ 0)
    (w : HeightOneSpectrum (𝓞 E)) :
    D.twistModulus ξ c ≤ w.asIdeal ↔ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus := by
  rw [twistModulus_def, ξ.modulusIdeal_eq_prod, w.isPrime.mul_le, w.isPrime.pow_le_iff hc,
    span_singleton_le_iff_mem, ← D.mem_auxiliaryPrimePlaces_iff,
    HeightOneSpectrum.prod_asIdeal_le_asIdeal_iff, Finset.mem_union]

/-- `D.twistModulus ξ 1` is the squarefree product of the auxiliary places and the modulus of `ξ`.
-/
theorem twistModulus_one_eq_prod [DecidableEq (HeightOneSpectrum (𝓞 E))] {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.twistModulus ξ 1 = ∏ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus, w.asIdeal := by
  rw [Finset.prod_union (D.disjoint_auxiliaryPrimePlaces_modulus ξ),
    D.prod_asIdeal_eq_span_auxiliaryLevelFactor (fun _ ↦ D.mem_auxiliaryPrimePlaces_iff),
    ← ξ.modulusIdeal_eq_prod, twistModulus_def, pow_one]

/-- Two matrices over `Ô ⧸ (D.twistModulus ξ 1) Ô` agree if their reductions at every
`w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus` agree. -/
theorem matrix_eq_of_forall_quotientCompletedIdealResidue_eq
    [DecidableEq (HeightOneSpectrum (𝓞 E))] {m : ℕ}
    {ι κ : Type*} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    {A B : Matrix ι κ (FiniteAdeleRing.integralAdeles (𝓞 E) E ⧸
      FiniteAdeleRing.completedIdeal E (D.twistModulus ξ 1))}
    (h : ∀ w (hw : w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus),
      A.map (w.quotientCompletedIdealResidue E
        ((D.twistModulus_le_asIdeal_iff ξ one_ne_zero w).mpr hw)) =
      B.map (w.quotientCompletedIdealResidue E
        ((D.twistModulus_le_asIdeal_iff ξ one_ne_zero w).mpr hw))) : A = B := by
  ext i j
  exact FiniteAdeleRing.eq_of_forall_quotientCompletedIdealResidue_eq
    (D.twistModulus_one_eq_prod ξ) fun w hw ↦ congrFun (congrFun (h w hw) i) j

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

/-- The twist modulus is nonzero: it contains the positive integer
`ξ.modulusNorm * (D.p₀ * D.p₁) ^ c`. -/
theorem twistModulus_ne_bot {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (c : ℕ) :
    D.twistModulus ξ c ≠ ⊥ := by
  intro h
  have hmem := D.modulusNorm_mul_auxiliaryLevel_pow_mem_twistModulus ξ c
  rw [h, Submodule.mem_bot, Nat.cast_eq_zero] at hmem
  exact (Nat.mul_pos (MFoldTwist.modulusNorm_pos _)
    (pow_pos (Nat.mul_pos D.prime_p₀.pos D.prime_p₁.pos) _)).ne' hmem

/-- For `c ≠ 0`, the places of the modulus with finite part `D.twistModulus ξ c` are the auxiliary
places of `D` together with the places in `ξ.modulus`. -/
theorem mem_support_ofIdeal_twistModulus_iff [DecidableEq (HeightOneSpectrum (𝓞 E))] {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {c : ℕ} (hc : c ≠ 0) (w : HeightOneSpectrum (𝓞 E)) :
    w ∈ (Modulus.ofIdeal (D.twistModulus ξ c) (D.twistModulus_ne_bot ξ c)).support ↔
      w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus := by
  rw [Modulus.mem_support_iff, Modulus.ofIdeal_finitePart, Ideal.dvd_iff_le]
  exact D.twistModulus_le_asIdeal_iff ξ hc w

/-- For `c ≠ 0`, the support consists of the auxiliary places and the twist places. -/
theorem support_ofIdeal_twistModulus [DecidableEq (HeightOneSpectrum (𝓞 E))] {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) {c : ℕ} (hc : c ≠ 0) :
    (Modulus.ofIdeal (D.twistModulus ξ c) (D.twistModulus_ne_bot ξ c)).support =
      D.auxiliaryPrimePlaces ∪ ξ.modulus :=
  Finset.ext (D.mem_support_ofIdeal_twistModulus_iff ξ hc)

/-- The modulus with finite part `D.twistModulus ξ c` is conjugation-free: its places lie among the
auxiliary places of `D` and the places of `ξ`, which contain no conjugate pair
(`disjoint_union_complexConj_auxiliaryPrimePlaces`). -/
theorem isConjFree_ofIdeal_twistModulus {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    (c : ℕ) : (Modulus.ofIdeal (D.twistModulus ξ c) (D.twistModulus_ne_bot ξ c)).IsConjFree := by
  classical
  -- A place dividing `D.twistModulus ξ c` divides `D.twistModulus ξ (c + 1)`.
  have hsub (w : HeightOneSpectrum (𝓞 E)) (hw : D.twistModulus ξ c ≤ w.asIdeal) :
      w ∈ (D.auxiliaryPrimePlaces : Set (HeightOneSpectrum (𝓞 E))) ∪ (ξ.modulus : Set _) := by
    have hle : D.twistModulus ξ (c + 1) ≤ D.twistModulus ξ c := by
      rw [twistModulus_def, twistModulus_def]
      exact Ideal.mul_mono_left (Ideal.pow_le_pow_right c.le_succ)
    rw [← Finset.coe_union]
    exact Finset.mem_coe.mpr ((D.twistModulus_le_asIdeal_iff ξ c.succ_ne_zero w).mp (hle.trans hw))
  exact Modulus.isConjFree_iff.mpr fun w hw hw' ↦ HeightOneSpectrum.conjPlace_notMem_of_disjoint
    (D.disjoint_union_complexConj_auxiliaryPrimePlaces ξ) (hsub w hw) (hsub _ hw')

/-- The grid modulus `ϖ ^ b · Q(ξ)` as a ray class modulus with empty infinite part. -/
def gridRayModulus {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) : Modulus E :=
  Modulus.ofIdeal (D.twistModulus ξ D.b) (D.twistModulus_ne_bot ξ D.b)

/-- The finite part of `gridRayModulus ξ` is `twistModulus ξ D.b`. -/
@[simp]
theorem gridRayModulus_finitePart {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    (D.gridRayModulus ξ).finitePart = D.twistModulus ξ D.b :=
  (rfl)

/-- The infinite part of `gridRayModulus ξ` is empty. -/
theorem gridRayModulus_infinitePart {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    (D.gridRayModulus ξ).infinitePart = ∅ :=
  Modulus.ofIdeal_infinitePart _ _

/-- The grid ray modulus is conjugation-free. -/
theorem isConjFree_gridRayModulus {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    (D.gridRayModulus ξ).IsConjFree :=
  D.isConjFree_ofIdeal_twistModulus ξ D.b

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

/-! ### The twisted lift character -/

local notation "s" => 22 * D.e

local notation "U" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom
  (ideleNormMap (maximalRealSubfield (P.hostField (22 * D.e))) (P.hostField (22 * D.e))))

/-- The twisted lift character `μ_j⁰ ξ` of the norm-one ideles: the untwisted lift character
`D.untwistedLiftChar υ j` times the character of the twist `ξ`. -/
def liftChar {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (υ : U →ₜ* Circle) (j : ℕ) :
    U →ₜ* Circle :=
  D.untwistedLiftChar υ j * ξ.toTameCharacter.toContinuousMonoidHom

/-- The defining formula of `liftChar`. -/
theorem liftChar_def {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (υ : U →ₜ* Circle)
    (j : ℕ) :
    D.liftChar ξ υ j = D.untwistedLiftChar υ j * ξ.toTameCharacter.toContinuousMonoidHom :=
  (rfl)

/-- If `υ` has weight one and trivial tame part, `μ_j⁰ ξ` has weight `-κ_j` and, on any set `S` of
places containing the auxiliary places and the modulus of `ξ`, tame part `ω ^ j` times the residue
characters of `ξ`, both extended by `1` to `S`. -/
theorem hasWeightTamePart_liftChar {m : ℕ} (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m)
    {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType s).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ) (j : ℕ)
    {S : Finset (HeightOneSpectrum (𝓞 E))} (hauxS : D.auxiliaryPrimePlaces ⊆ S)
    (hξS : ξ.modulus ⊆ S) :
    (P.hostCMType s).HasWeightTamePart
      (fun w ↦ -(D.liftWeight j (P.hostPlaceEquiv s w) : ℤ))
      (CMType.extendTamePart (S := S)
          (fun w : D.auxiliaryPrimePlaces ↦ D.completedAuxiliaryResidueChar w ^ j) *
        CMType.extendTamePart (S := S) ξ.toTameCharacter.residueCharacter)
      (D.liftChar ξ υ j) := by
  have h := ((D.hasWeightTamePart_untwistedLiftChar hυ j).extendTamePart hauxS).mul
    ((ξ.toTameCharacter.hasWeightTamePart (P.hostCMType s)).extendTamePart hξS)
  rwa [add_zero] at h

/-- If `υ` has weight one and trivial tame part, then for `1 ≤ j ≤ 2 ^ D.e` and `c ≠ 0` the
character `(υ ^ (-Δ) χ_M) ^ j ξ ^ j`, with `Δ = 2 (3 ^ e') ^ 8`, is tame for `D.twistModulus ξ c`
with weight `-j Δ` and tame part `D.chainTamePart ξ j`. This character is `μ_{i+j}⁰ / μ_i⁰ · ξ ^ j`
for every `i`, by `untwistedLiftChar_add_div_untwistedLiftChar`. -/
theorem isTameFor_twistModulus_zpow_mul_chiM_pow_mul [DecidableEq (HeightOneSpectrum (𝓞 E))]
    {υ : U →ₜ* Circle}
    (hυ : (P.hostCMType s).HasWeightTamePart (Q := D.auxiliaryPrimePlaces) 1 1 υ)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) (2 ^ D.e)) {j : ℕ} (hj₁ : 1 ≤ j) (hj₂ : j ≤ 2 ^ D.e)
    {c : ℕ} (hc : c ≠ 0) :
    (P.hostCMType s).IsTameFor (D.twistModulus ξ c)
      ((υ ^ (-(2 * ((((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℤ))) * D.chiM) ^ j *
        ξ.toTameCharacter.toContinuousMonoidHom ^ j)
      (fun _ ↦ -((2 * j * ((3 : ℕ) ^ D.e') ^ 8 : ℕ) : ℤ))
      (tamePartCharacter (D.twistModulus ξ c)
        (fun w hw ↦ (D.twistModulus_le_asIdeal_iff ξ hc w).mpr hw)
        (fun w : (D.auxiliaryPrimePlaces ∪ ξ.modulus : Finset (HeightOneSpectrum (𝓞 E))) ↦
          D.chainTamePart ξ j w.val)) := by
  have h := ((D.hasWeightTamePart_zpow_mul_chiM_pow hυ j).extendTamePart
      (S := D.auxiliaryPrimePlaces ∪ ξ.modulus) Finset.subset_union_left).mul
    (((ξ.toTameCharacter.hasWeightTamePart (P.hostCMType s)).pow j).extendTamePart
      Finset.subset_union_right)
  rw [smul_zero, add_zero] at h
  refine D.isTameFor_twistModulus_of_chainTamePart _ ξ hj₁ hj₂ hc ?_
  convert h using 1
  -- Both tame parts are `ω ^ j` at the auxiliary places and `ψ_w ^ j` at the places of `ξ`.
  funext w
  by_cases ha : w.val ∈ D.auxiliaryPrimePlaces <;> by_cases hm : w.val ∈ ξ.modulus <;>
    simp [ha, hm, chainTamePart_def]

end TauCeti.OneSidedBound.AdmissibleData
