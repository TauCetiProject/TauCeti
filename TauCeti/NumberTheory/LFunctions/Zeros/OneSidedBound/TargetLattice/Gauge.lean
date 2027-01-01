/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.ColengthIndex
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.DivisibilityNormalization
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegralRamifiedSourceForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice.Definite
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.TwistedLattice
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamifyingOperator

/-!
# The gauge-based target lattice and gain-normalized index bounds

Let `D` be admissible data with chain length `m = 2 ^ D.e`, host field `E = P.hostField (22 * D.e)`
and CM type `Φ = P.hostCMType (22 * D.e)`. This file builds the gauge-based twisted lattice
`D.chainGaugeTargetLattice` of a family `Θ` of lifts into algebraic modular forms of weight
`(μ, e)`, level `D.chainLevel blocks ξ` and character `D.chainLevelChar blocks ξ` on the standard
definite hermitian space of rank `n`: a lift is integral at a prime-adic pair `ι` when its Weyl
gauge is at most `1` at every finite adelic point (`TauCeti.CMType.integralFormsOfLevel`), and a
twist `ξ` is allowed at a prime when the norm of its modulus is prime to it.

Using this gauge integrality, multiplying a form of gauge at most `p ^ (loss p - gain p)` by the
rational inverse gain factor `D.inverseGainFactor loss` produces a gauge-integral form whenever
`loss` is nonpositive outside `D.normalizationPrimes`. Applying this across all allowed twists
gives gauge-based integrality of gain-normalized vectors. Writing `𝒮 = D.sourceForms`,
`𝒮_ram = D.ramifiedSourceForms`, and `𝒮_int = D.integralRamifiedSourceForms`, this yields a
conditional logarithmic index bound `#t · dim 𝒮_ram · (2 · D.errorUnit)` (via the codimension bound
`dim 𝒮 ≤ 2 dim 𝒮_ram`) for any finite family drawn from finitely many gain-normalized translates
`D.inverseGainFactor (fun p ↦ (err p.val : ℝ)) • f k '' 𝒮_int` (`k ∈ t`), assuming a loss
`err : ℕ → ℝ≥0` that vanishes outside `D.normalizationPrimes` and has prime-log sums at most
`D.errorUnit`, plus, for each `k ∈ t` and each prime-adic pair `ι`, a submodule of `𝒮_ram` of
colength dividing `p ^ j` with `j ≤ err p · dim 𝒮` on which all allowed lifts satisfy the net-gain
gauge bound.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.chainGaugeTargetLattice`: the gauge-based twisted lattice
  of a family of lifts into forms of levels `D.chainLevel` and characters `D.chainLevelChar`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_integralVectors_chainGaugeTargetLattice_iff`: a vector
  is integral at `ι` exactly when its lift is a gauge-integral form at every twist allowed at `ι`.
* `TauCeti.OneSidedBound.AdmissibleData.chainGaugeTargetLattice_normSqAt_eq_weylLevelFormNormSqAt`:
  the conjugate squared norm equals `weylLevelFormNormSqAt` of the distinguished lift.
* `TauCeti.OneSidedBound.AdmissibleData.inverseGainFactor_smul_mem_integralFormsOfLevel`: scaling
  by `D.inverseGainFactor` turns a net-gain gauge bound into a gauge-integral form.
* `TauCeti.OneSidedBound.AdmissibleData.inverseGainFactor_smul_mem_integralVectors_chainGaugeTargetLattice`:
  the same for membership in the integral vectors of `D.chainGaugeTargetLattice`.
* `TauCeti.OneSidedBound.AdmissibleData.indexLe_of_mem_biUnion_image_inverseGainFactor_chainGaugeTargetLattice`:
  conditional index bound `#t · dim 𝒮_ram · (2 · D.errorUnit)` for a family drawn from finitely
  many gain-normalized translates of `𝒮_int`, assuming a loss `err` vanishing outside
  `D.normalizationPrimes` with prime-log sums at most `D.errorUnit` and, at each pair, a submodule
  of `𝒮_ram` of colength dividing `p ^ j` (`j ≤ err p · dim 𝒮`) on which all allowed lifts satisfy
  the net-gain gauge bound.
* `TauCeti.OneSidedBound.AdmissibleData.indexLe_of_mem_image_inverseGainFactor_chainGaugeTargetLattice`:
  the single-translate specialization under the same hypotheses on `err` and the local submodules.

## Provenance

The gauge-based target lattice follows `New.Data.targetLattice`,
`New.Data.mem_integralVectors_targetLattice`, and `New.Data.normSqAt_targetLattice` of
`New/Reduction/IntegralTargetForms.lean`, and the gain-normalized integrality and index bounds
follow `New.Data.normalizedPoincare_mem_integralVectors`,
`New.Data.indexLe_of_mem_image_normalizedPoincare`, and `New.Data.indexLe_normalizedPoincare` of
`New/Reduction/ShortAndEnough.lean` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open Finset Module NumberField Real TauCeti.DualWeylModule TauCeti.GlobalNumberFields
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "Φ" => P.hostCMType (22 * D.e)
local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

private theorem norm_iso_inverseGainFactor_mul_rpow_le_one (ι : PrimePadicIso)
    (loss : Nat.Primes → ℝ)
    (hloss : ι.primeIndex ∉ D.normalizationPrimes → loss ι.primeIndex ≤ 0) :
    ‖ι.iso (D.inverseGainFactor loss : ℚ)‖ *
      (ι.prime : ℝ) ^ (loss ι.primeIndex - D.primeGain ι.primeIndex) ≤ 1 := by
  have hle := ι.norm_iso_inverseGainFactor_mul_rpow_le_one D.normalizationPrimes D.primeGain loss
    fun hp ↦ by
      rw [D.primeGain_eq_zero_of_notMem_smallNonsplitPrimes
        fun hs ↦ hp (D.mem_normalizationPrimes.mpr (Or.inr hs))]
      exact hloss hp
  have hdef : D.normalizationPrimes.inverseGainFactor D.primeGain loss =
      D.inverseGainFactor loss := by
    rw [D.normalizationPrimes_def]
    exact (D.inverseGainFactor_def loss).symm
  rwa [hdef] at hle

section GaugeLattice

variable [IsCMField (P.hostField (22 * D.e))] [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  {n : ℕ} (μ : InfinitePlace (P.hostField (22 * D.e)) → YoungDiagram)
  (e : InfinitePlace (P.hostField (22 * D.e)) → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => CMType.schurWeightRep (P.hostCMType (22 * D.e)) n μ e

variable (blocks : Fin n → ℕ) {U : Type*} [AddCommMonoid U] [Module ℂ U]
  [∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    Fintype (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n)))
      (D.chainLevel blocks ξ :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n))))]
  (Θ : ∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e), U →ₗ[ℂ]
    (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).algebraicModularFormsOfLevel
      ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
      (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ))

local notation "Classes[" ξ "]" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints X : Set (finiteAdelicUnitaryGroup E (Fin n)))
  (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup E (Fin n)))
local notation "Forms[" ξ "]" =>
  FramedHermitianSpace.algebraicModularFormsOfLevel X ρ
    (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)

/-- The gauge-based twisted lattice of a family `Θ` of lifts into algebraic modular forms of weight
`(μ, e)`, levels `D.chainLevel blocks ξ` and characters `D.chainLevelChar blocks ξ` on the standard
definite hermitian space of rank `n`. Integrality at a prime-adic pair `ι` is read through the Weyl
gauge at every finite adelic point (`TauCeti.CMType.integralFormsOfLevel`), and a twist `ξ` is
allowed at a prime `ℓ` when the norm of its modulus is prime to `ℓ`. -/
abbrev chainGaugeTargetLattice :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] :=
      fun ξ ↦ (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] :=
      fun ξ ↦ (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    TwistedLattice (fun ξ : Twists ↦ Forms[ξ])
      (Classes[1] × ∀ τ, BoundedSSYT n (μ τ)) U :=
  (Φ).twistedLatticeOfIntegralForms μ e (D.chainLevel blocks) (D.chainLevelChar blocks) Θ
    fun ξ ℓ ↦ ξ.AllowedAt ℓ

/-- A vector is integral at `ι` in `D.chainGaugeTargetLattice` exactly when its lift is a
gauge-integral form at every twist allowed at the prime of `ι`. -/
theorem mem_integralVectors_chainGaugeTargetLattice_iff (ι : PrimePadicIso) {u : U} :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] :=
      fun ξ ↦ (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] :=
      fun ξ ↦ (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    u ∈ (D.chainGaugeTargetLattice μ e blocks Θ).integralVectors ι ↔
      ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex →
        Θ ξ u ∈ (Φ).integralFormsOfLevel μ e ι.prime ι.iso.toRingHom
          (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ) :=
  (Φ).mem_integralVectors_twistedLatticeOfIntegralForms_iff μ e (D.chainLevel blocks)
    (D.chainLevelChar blocks) Θ _ ι

/-- The conjugate squared norm in `D.chainGaugeTargetLattice` equals `weylLevelFormNormSqAt` of
the distinguished lift, since every class stabiliser of `D.chainLevel` on a definite space is
trivial. -/
theorem chainGaugeTargetLattice_normSqAt_eq_weylLevelFormNormSqAt (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] :=
      fun ξ ↦ (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] :=
      fun ξ ↦ (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    (D.chainGaugeTargetLattice μ e blocks Θ).normSqAt σ u =
      (X).weylLevelFormNormSqAt (fun _ ↦ n) μ ρ (D.chainLevel blocks 1)
        (D.chainLevelChar blocks 1) σ (Θ 1 u) :=
  (Φ).twistedLatticeOfIntegralForms_normSqAt_eq_weylLevelFormNormSqAt μ e (D.chainLevel blocks)
    (D.chainLevelChar blocks) Θ _ (fun q ↦ by
      rw [D.mackeySubgroup_chainLevel_eq_bot (X) blocks 1 q.out, Subgroup.card_bot]) σ u

/-! ### Gain-normalized gauge integrality -/

/-- Multiplying a form of Weyl gauge at most `p ^ (loss p - gain p)` by the rational inverse gain
factor `D.inverseGainFactor loss` yields a gauge-integral form, provided `loss p ≤ 0` when `p` is
outside `D.normalizationPrimes`. -/
theorem inverseGainFactor_smul_mem_integralFormsOfLevel (ι : PrimePadicIso)
    (loss : Nat.Primes → ℝ)
    (hloss : ι.primeIndex ∉ D.normalizationPrimes → loss ι.primeIndex ≤ 0)
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ : K →* ℂ}
    {φ : (X).algebraicModularFormsOfLevel ρ K χ}
    (hφ : (Φ).GaugeLe μ e ι.prime ι.iso.toRingHom 1
      ((ι.prime : ℝ) ^ (loss ι.primeIndex - D.primeGain ι.primeIndex)) φ.val) :
    ((D.inverseGainFactor loss : ℚ) : ℂ) • φ ∈
      (Φ).integralFormsOfLevel μ e ι.prime ι.iso.toRingHom K χ :=
  hφ.smul_mem_integralFormsOfLevel (D.norm_iso_inverseGainFactor_mul_rpow_le_one ι loss hloss)

/-- If every allowed lift of `u` has Weyl gauge at most `p ^ (loss p - gain p)` at `ι`, then
`D.inverseGainFactor loss • u` is an integral vector of `D.chainGaugeTargetLattice` at `ι`, provided
`loss p ≤ 0` when `p` is outside `D.normalizationPrimes`. -/
theorem inverseGainFactor_smul_mem_integralVectors_chainGaugeTargetLattice (ι : PrimePadicIso)
    (loss : Nat.Primes → ℝ)
    (hloss : ι.primeIndex ∉ D.normalizationPrimes → loss ι.primeIndex ≤ 0)
    {u : U}
    (hu : ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex →
      (Φ).GaugeLe μ e ι.prime ι.iso.toRingHom 1
        ((ι.prime : ℝ) ^ (loss ι.primeIndex - D.primeGain ι.primeIndex)) (Θ ξ u).val) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] :=
      fun ξ ↦ (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] :=
      fun ξ ↦ (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    ((D.inverseGainFactor loss : ℚ) : ℂ) • u ∈
      (D.chainGaugeTargetLattice μ e blocks Θ).integralVectors ι :=
  (Φ).smul_mem_integralVectors_twistedLatticeOfIntegralForms μ e (D.chainLevel blocks)
    (D.chainLevelChar blocks) Θ _ ι (D.norm_iso_inverseGainFactor_mul_rpow_le_one ι loss hloss) hu

end GaugeLattice

/-! ### Index bounds for gain-normalized translates of integral ramified source forms -/

section RamifiedIndex

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

variable [IsCMField (P.hostField (22 * D.e))]
  {n : ℕ} (μ : InfinitePlace (P.hostField (22 * D.e)) → YoungDiagram)
  (e : InfinitePlace (P.hostField (22 * D.e)) → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => CMType.schurWeightRep (P.hostCMType (22 * D.e)) n μ e

variable (blocks : Fin n → ℕ) {U : Type*} [AddCommMonoid U] [Module ℂ U]
  [∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    Fintype (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n)))
      (D.chainLevel blocks ξ :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n))))]
  (Θ : ∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e), U →ₗ[ℂ]
    (FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).algebraicModularFormsOfLevel
      ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
      (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ))

local notation "Forms[" ξ "]" =>
  FramedHermitianSpace.algebraicModularFormsOfLevel X ρ
    (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)

/-- **Index bound for finitely many gain-normalized translates.** Let `𝒮 = D.sourceForms`,
`𝒮_ram = D.ramifiedSourceForms`, and `𝒮_int = D.integralRamifiedSourceForms`. Suppose
`err : ℕ → ℝ≥0` vanishes outside `D.normalizationPrimes` and has prime-log sums bounded by
`D.errorUnit`, and write `c_B = D.inverseGainFactor (fun p ↦ (err p.val : ℝ))`. If for each
translate `k ∈ t` and each prime-adic pair `ι` there is an `ι.integers`-submodule `S` of `𝒮_ram`
whose colength relative to `D.ramifiedSourceLatticeAt ι` divides `ι.prime ^ j` with
`j ≤ err ι.prime · dim 𝒮`, such that all allowed lifts of `f k φ` for `φ ∈ S` satisfy the net-gain
Weyl gauge bound, then any finite family drawn from the gain-normalized images
`c_B • f k '' 𝒮_int` (`k ∈ t`) has logarithmic index at most `#t · dim 𝒮_ram · (2 · D.errorUnit)`
in `D.chainGaugeTargetLattice`. -/
theorem indexLe_of_mem_biUnion_image_inverseGainFactor_chainGaugeTargetLattice
    {κ I : Type*} [Fintype I] [DecidableEq I]
    (t : Finset κ) (f : κ → D.ramifiedSourceForms →ₗ[ℂ] U) (err : ℕ → ℝ≥0) {y : I → U}
    (herr_zero : ∀ p : Nat.Primes, p ∉ D.normalizationPrimes → err p.val = 0)
    (herr_sum : ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) →
      ∑ p ∈ A, (err p : ℝ) * log p ≤ D.errorUnit)
    (hlocal : ∀ k ∈ t, ∀ ι : PrimePadicIso,
      ∃ (j : ℕ) (S : Submodule ι.integers D.ramifiedSourceForms),
        (j : ℝ) ≤ (err ι.prime : ℝ) * finrank ℂ D.sourceForms ∧
        (D.ramifiedSourceLatticeAt ι).ColengthDvd S ((ι.prime : ι.integers) ^ j) ∧
        ∀ φ ∈ S, ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex →
          (Φ).GaugeLe μ e ι.prime ι.iso.toRingHom 1
            ((ι.prime : ℝ) ^ ((err ι.prime : ℝ) - D.primeGain ι.primeIndex))
            (Θ ξ (f k φ)).val)
    (hy : ∀ i : I, ∃ k ∈ t,
      y i ∈ (((D.inverseGainFactor (fun p ↦ (err p.val : ℝ)) : ℚ) : ℂ) • f k) ''
        {φ : D.ramifiedSourceForms | (φ : D.sourceForms) ∈ D.integralRamifiedSourceForms}) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] :=
      fun ξ ↦ (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] :=
      fun ξ ↦ (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    PrimePadicIso.IndexLe (D.chainGaugeTargetLattice μ e blocks Θ).integralVectors y
      ((t.card : ℝ) * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)) := by
  let loss : Nat.Primes → ℝ := fun p ↦ (err p.val : ℝ)
  have hsum : ∑ _ ∈ t, (finrank ℂ D.ramifiedSourceForms : ℝ) * (2 * D.errorUnit) =
      (t.card : ℝ) * finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [← hsum]
  exact PrimePadicIso.indexLe_of_mem_biUnion_image_of_colengthDvd
    (A := fun _ ↦ {φ : D.ramifiedSourceForms |
      (φ : D.sourceForms) ∈ D.integralRamifiedSourceForms}) t
    (fun k ↦ ((D.inverseGainFactor loss : ℚ) : ℂ) • f k)
    (fun _ p ↦ err p * finrank ℂ D.sourceForms)
    (fun _ _ A hA ↦ by
      have hdim : (finrank ℂ D.sourceForms : ℝ) ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
        exact_mod_cast D.finrank_sourceForms_le_two_mul_finrank_ramifiedSourceForms
      calc ∑ p ∈ A, ((err p * finrank ℂ D.sourceForms : ℝ≥0) : ℝ) * log p
          = (finrank ℂ D.sourceForms : ℝ) * ∑ p ∈ A, (err p : ℝ) * log p := by
            rw [mul_sum]
            exact sum_congr rfl fun p _ ↦ by push_cast; ring
        _ ≤ (2 * finrank ℂ D.ramifiedSourceForms : ℝ) * D.errorUnit :=
            mul_le_mul hdim (herr_sum A hA)
              (sum_nonneg fun p _ ↦ mul_nonneg (err p).coe_nonneg (log_natCast_nonneg p))
              (by positivity)
        _ = (finrank ℂ D.ramifiedSourceForms : ℝ) * (2 * D.errorUnit) := by ring)
    (fun k hk ι ↦ by
      obtain ⟨j, S, hj, hcol, hgauge⟩ := hlocal k hk ι
      refine ⟨D.ramifiedSourceLatticeAt ι, fun φ hφ ↦
        (D.mem_ramifiedSourceLatticeAt_iff ι).mpr
          (D.mem_integralSourceForms_of_mem_integralRamifiedSourceForms hφ ι), j,
        by simpa using hj, hcol.mono le_rfl fun φ hφ ↦ ?_⟩
      rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.smul_apply]
      refine D.inverseGainFactor_smul_mem_integralVectors_chainGaugeTargetLattice μ e blocks Θ ι
        loss (fun hnot ↦ by dsimp only [loss]; rw [herr_zero ι.primeIndex hnot]; simp)
        fun ξ hξ ↦ ?_
      simpa [loss, PrimePadicIso.coe_primeIndex] using hgauge φ hφ ξ hξ)
    (fun i ↦ by simpa only [Set.mem_iUnion, exists_prop] using hy i)

/-- Single-translate specialization of
`indexLe_of_mem_biUnion_image_inverseGainFactor_chainGaugeTargetLattice`: under the same hypotheses
on `err` and the local submodules, a finite family drawn from one gain-normalized image
`c_B • f '' 𝒮_int`, with `c_B = D.inverseGainFactor (fun p ↦ (err p.val : ℝ))` and
`𝒮_int = D.integralRamifiedSourceForms`, has logarithmic index at most
`dim 𝒮_ram · (2 · D.errorUnit)` in `D.chainGaugeTargetLattice` (where
`𝒮_ram = D.ramifiedSourceForms`). -/
theorem indexLe_of_mem_image_inverseGainFactor_chainGaugeTargetLattice
    {I : Type*} [Fintype I] [DecidableEq I]
    (f : D.ramifiedSourceForms →ₗ[ℂ] U) (err : ℕ → ℝ≥0) {y : I → U}
    (herr_zero : ∀ p : Nat.Primes, p ∉ D.normalizationPrimes → err p.val = 0)
    (herr_sum : ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) →
      ∑ p ∈ A, (err p : ℝ) * log p ≤ D.errorUnit)
    (hlocal : ∀ ι : PrimePadicIso,
      ∃ (j : ℕ) (S : Submodule ι.integers D.ramifiedSourceForms),
        (j : ℝ) ≤ (err ι.prime : ℝ) * finrank ℂ D.sourceForms ∧
        (D.ramifiedSourceLatticeAt ι).ColengthDvd S ((ι.prime : ι.integers) ^ j) ∧
        ∀ φ ∈ S, ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex →
          (Φ).GaugeLe μ e ι.prime ι.iso.toRingHom 1
            ((ι.prime : ℝ) ^ ((err ι.prime : ℝ) - D.primeGain ι.primeIndex))
            (Θ ξ (f φ)).val)
    (hy : ∀ i : I,
      y i ∈ (((D.inverseGainFactor (fun p ↦ (err p.val : ℝ)) : ℚ) : ℂ) • f) ''
        {φ : D.ramifiedSourceForms | (φ : D.sourceForms) ∈ D.integralRamifiedSourceForms}) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] :=
      fun ξ ↦ (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] :=
      fun ξ ↦ (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    PrimePadicIso.IndexLe (D.chainGaugeTargetLattice μ e blocks Θ).integralVectors y
      (finrank ℂ D.ramifiedSourceForms * (2 * D.errorUnit)) := by
  simpa using D.indexLe_of_mem_biUnion_image_inverseGainFactor_chainGaugeTargetLattice μ e blocks Θ
    ({()} : Finset Unit) (fun _ ↦ f) err herr_zero herr_sum (fun _ _ ↦ hlocal)
    (fun i ↦ ⟨(), mem_singleton_self (), hy i⟩)

end RamifiedIndex

end TauCeti.OneSidedBound.AdmissibleData
