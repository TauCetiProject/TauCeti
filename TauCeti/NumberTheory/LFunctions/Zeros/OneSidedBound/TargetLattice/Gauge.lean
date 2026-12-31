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
gives gauge-based integrality of gain-normalized vectors and, via local colength witnesses on the
integral ramified source forms and the codimension bound `dim 𝒮 ≤ 2 dim 𝒮_ram`, the logarithmic
index bound `#t · dim 𝒮_ram · (2 · D.errorUnit)` for families drawn from finitely many normalized
translates.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.chainGaugeTargetLattice`: the gauge-based twisted lattice
  of a family of lifts into forms of levels `D.chainLevel` and characters `D.chainLevelChar`.
* `TauCeti.OneSidedBound.AdmissibleData.ramifiedSourceLatticeAt`: the `ι.integers`-submodule of
  ramified source forms integral at a prime-adic pair `ι`.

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
  index bound `#t · dim 𝒮_ram · (2 · D.errorUnit)` for a family drawn from finitely many
  gain-normalized translates of integral ramified source forms.
* `TauCeti.OneSidedBound.AdmissibleData.indexLe_of_mem_image_inverseGainFactor_chainGaugeTargetLattice`:
  the single-translate specialization.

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
      (Φ).integralFormsOfLevel μ e ι.prime ι.iso.toRingHom K χ := by
  rw [CMType.mem_integralFormsOfLevel]
  have hsmul := hφ.smul ((D.inverseGainFactor loss : ℚ) : ℂ)
  have hle : ‖ι.iso.toRingHom ((D.inverseGainFactor loss : ℚ) : ℂ)‖ *
      (ι.prime : ℝ) ^ (loss ι.primeIndex - D.primeGain ι.primeIndex) ≤ 1 := by
    have hp : (1 : ℝ) ≤ ι.prime := by exact_mod_cast ι.fact_prime.out.one_le
    have hp_pos : (0 : ℝ) < ι.prime := by positivity
    have hidx : (⟨ι.prime, ι.fact_prime.out⟩ : Nat.Primes) = ι.primeIndex :=
      Subtype.ext ι.coe_primeIndex.symm
    rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_ratCast, D.inverseGainFactor_def,
      PadicAlgCl.norm_ratCast_inverseGainFactor, hidx]
    split_ifs with hmem
    · rw [← Real.rpow_intCast, ← Real.rpow_add hp_pos]
      have hfl := Int.floor_le (D.primeGain ι.primeIndex - loss ι.primeIndex)
      exact Real.rpow_le_one_of_one_le_of_nonpos hp (by linarith)
    · have hnot' : ι.primeIndex ∉ D.normalizationPrimes := by
        rw [D.mem_normalizationPrimes]
        rintro (hN | hs)
        · exact hmem (Finset.mem_insert.mpr (Or.inl (Subtype.ext hN)))
        · exact hmem (Finset.mem_insert.mpr (Or.inr hs))
      have hnot : ι.primeIndex ∉ smallNonsplitPrimes P.d D.x₁ :=
        fun hs ↦ hnot' (D.mem_normalizationPrimes.mpr (Or.inr hs))
      rw [one_mul, D.primeGain_eq_zero_of_notMem_smallNonsplitPrimes hnot, sub_zero]
      exact Real.rpow_le_one_of_one_le_of_nonpos hp (hloss hnot')
  intro g
  simpa only [mul_one, Submodule.coe_smul] using (CMType.gaugeLe_iff.mp (hsmul.mono hle)) g

/-- If every allowed lift of `u` has Weyl gauge at most `p ^ (loss p - gain p)` at `ι`, then
`D.inverseGainFactor loss • u` is an integral vector of `D.chainGaugeTargetLattice` at `ι`. -/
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
      (D.chainGaugeTargetLattice μ e blocks Θ).integralVectors ι := by
  rw [D.mem_integralVectors_chainGaugeTargetLattice_iff μ e blocks Θ ι]
  intro ξ hξ
  rw [map_smul]
  exact D.inverseGainFactor_smul_mem_integralFormsOfLevel μ e ι loss hloss (hu ξ hξ)

end GaugeLattice

/-! ### Index bounds for gain-normalized translates of integral ramified source forms -/

section RamifiedIndex

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]
  [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
    DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]

/-- The `ι.integers`-submodule of ramified source forms integral at a prime-adic pair `ι`. -/
def ramifiedSourceLatticeAt (ι : PrimePadicIso) :
    Submodule ι.integers D.ramifiedSourceForms where
  carrier := {φ | (φ : D.sourceForms) ∈ D.integralSourceForms ι.prime ι.iso.toRingHom}
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' a _ hφ := Submodule.smul_mem _ (⟨a, RingHom.mem_integralScalarSubring.2
    (PrimePadicIso.mem_integers.1 a.property)⟩ :
      RingHom.integralScalarSubring ι.iso.toRingHom) hφ

/-- A ramified source form belongs to `D.ramifiedSourceLatticeAt ι` exactly when it is integral at
the prime-adic embedding of `ι`. -/
@[simp]
theorem mem_ramifiedSourceLatticeAt_iff (ι : PrimePadicIso) {φ : D.ramifiedSourceForms} :
    φ ∈ D.ramifiedSourceLatticeAt ι ↔
      (φ : D.sourceForms) ∈ D.integralSourceForms ι.prime ι.iso.toRingHom :=
  Iff.rfl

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

/-- **Index bound for finitely many gain-normalized translates.** Suppose `err : ℕ → ℝ≥0` vanishes
outside `D.normalizationPrimes` and has prime-log sums bounded by `D.errorUnit`. If for each
translate `k ∈ t` and each prime-adic pair `ι`, a submodule `S` of `D.ramifiedSourceForms` of
colength dividing `ι.prime ^ j` with `j ≤ err ι.prime · dim 𝒮` satisfies the net-gain Weyl gauge
bound on all allowed lifts of `f k`, then any finite family drawn from the gain-normalized images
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
        D.mem_integralSourceForms_of_mem_integralRamifiedSourceForms hφ ι, j,
        by simpa using hj, hcol.mono le_rfl fun φ hφ ↦ ?_⟩
      rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.smul_apply]
      refine D.inverseGainFactor_smul_mem_integralVectors_chainGaugeTargetLattice μ e blocks Θ ι
        loss (fun hnot ↦ by dsimp only [loss]; rw [herr_zero ι.primeIndex hnot]; simp)
        fun ξ hξ ↦ ?_
      simpa [loss, PrimePadicIso.coe_primeIndex] using hgauge φ hφ ξ hξ)
    (fun i ↦ by simpa only [Set.mem_iUnion, exists_prop] using hy i)

/-- Single-translate specialization of
`indexLe_of_mem_biUnion_image_inverseGainFactor_chainGaugeTargetLattice`: a finite family drawn
from one gain-normalized image `c_B • f '' 𝒮_int` has logarithmic index at most
`dim 𝒮_ram · (2 · D.errorUnit)` in `D.chainGaugeTargetLattice`. -/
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
