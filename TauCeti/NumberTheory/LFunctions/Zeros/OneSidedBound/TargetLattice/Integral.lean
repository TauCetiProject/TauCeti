/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.ColengthDvd
public import TauCeti.NumberTheory.Height.IndexOverPairs
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.DivisibilityNormalization
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.IntegralRamifiedSourceForms
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TargetLattice
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.TwistedLattice
import TauCeti.NumberTheory.Height.ColengthIndex
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamifyingOperator

/-!
# The gauge-based target lattice and gain-normalized index bounds

In `TauCeti.OneSidedBound.AdmissibleData.chainTargetLattice`, integrality at a pair `ι` is read
from the Weyl coordinates at the chosen class representatives. For the target lattice of the
theta-lift argument, integrality is instead read through the Weyl gauge at every finite adelic
point (`TauCeti.CMType.integralFormsOfLevel`). This file assembles that gauge-based twisted
lattice (`TauCeti.OneSidedBound.AdmissibleData.integralChainTargetLattice`) from
`TauCeti.CMType.twistedLatticeOfIntegralForms`, using the chain levels `D.chainLevel blocks` and
characters `D.chainLevelChar blocks`.

We also establish the gauge-based prime-gain normalization: multiplying a form whose Weyl gauge at
every finite adelic point is bounded by `p ^ (loss p - gain p)` on a finite set `P` of primes (and
by `1` outside `P`) by the rational factor `P.inverseGainFactor gain loss` produces an integral
form. Passing this to `CMType.twistedLatticeOfIntegralForms` and to
`AdmissibleData.integralChainTargetLattice` gives the local integrality criterion and the
logarithmic index bound for families drawn from gain-normalized images of the integral ramified
source forms.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.integralChainTargetLattice`: the gauge-based twisted
  lattice of a family of lifts into the algebraic modular forms of the chain levels and characters.
* `TauCeti.OneSidedBound.AdmissibleData.integralRamifiedSubset`: the integral ramified source
  forms viewed as a subset of `D.ramifiedSourceForms`.

## Main results

* `TauCeti.CMType.inverseGainFactor_smul_mem_integralFormsOfLevel`: scaling a form with a net-gain
  gauge bound by `P.inverseGainFactor gain loss` yields an integral form.
* `TauCeti.CMType.inverseGainFactor_smul_mem_integralVectors_twistedLatticeOfIntegralForms`:
  corresponding integrality of vectors in `CMType.twistedLatticeOfIntegralForms`.
* `TauCeti.OneSidedBound.AdmissibleData.mem_integralVectors_integralChainTargetLattice_iff`:
  a vector is integral at `ι` in `integralChainTargetLattice` iff its lift at every allowed
  `m`-fold twist is an integral form at `ι`.
* `TauCeti.OneSidedBound.AdmissibleData.integralChainTargetLattice_normSqAt`: the conjugate
  squared norm in `integralChainTargetLattice` is the class sum of conjugated Gram norms.
* `TauCeti.OneSidedBound.AdmissibleData.inverseGainFactor_smul_mem_integralVectors_integralChainTargetLattice`:
  a net-gain gauge bound on all allowed lifts yields an integral vector in
  `integralChainTargetLattice` after scaling by `D.inverseGainFactor loss`.
* `TauCeti.OneSidedBound.AdmissibleData.indexLe_of_mem_image_inverseGainFactor_integralChainTargetLattice`:
  logarithmic index bound `#t * finrank ℂ D.ramifiedSourceForms * (2 * u_E)` for families of
  gain-normalized images of `D.integralRamifiedSubset` in `integralChainTargetLattice`.

## Provenance

The gauge-based target lattice follows `New.Data.targetLattice`,
`New.Data.mem_integralVectors_targetLattice`, and `New.Data.normSqAt_targetLattice` of
`New/Reduction/IntegralTargetForms.lean`, and the gain-normalized integrality and index bounds
follow `New.Data.normalizedPoincare_mem_integralVectors`,
`New.Data.indexLe_of_mem_image_normalizedPoincare`, and `New.Data.indexLe_normalizedPoincare` of
`New/Reduction/ShortAndEnough.lean`, in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open Finset Matrix Module NumberField Real TauCeti.DualWeylModule TauCeti.GlobalNumberFields
open TauCeti.finiteAdelicUnitaryGroup
open scoped NNReal

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [DecidableEq (InfinitePlace E)]
  (Φ : CMType E) {n : ℕ} (μ : InfinitePlace E → YoungDiagram) (e : InfinitePlace E → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => Φ.schurWeightRep n μ e

/-- Scaling a form whose Weyl gauge at every finite adelic point is at most
`p ^ (loss p - gain p)` when `p ∈ P` and at most `1` otherwise by the rational inverse gain factor
`P.inverseGainFactor gain loss` yields an integral form. -/
theorem inverseGainFactor_smul_mem_integralFormsOfLevel
    {K : Subgroup (finiteAdelicUnitaryGroup E (Fin n))} {χ : K →* ℂ}
    (ι : PrimePadicIso) (P : Finset Nat.Primes) (gain loss : Nat.Primes → ℝ)
    {φ : (X).algebraicModularFormsOfLevel ρ K χ}
    (hφ : ∀ g, weylGauge (N := fun _ ↦ n) ι.iso.toRingHom μ e
        (padicComponents ι.prime fun τ ↦
          ι.iso.toRingHom.comp (ComplexEmbedding.conjugate (Φ.embedding τ)))
        g (φ.val.val g).coords ≤
      if ι.primeIndex ∈ P then (ι.prime : ℝ) ^ (loss ι.primeIndex - gain ι.primeIndex) else 1) :
    ((P.inverseGainFactor gain loss : ℚ) : ℂ) • φ ∈
      Φ.integralFormsOfLevel μ e ι.prime ι.iso.toRingHom K χ := by
  refine Φ.smul_mem_integralFormsOfLevel_of_weylGauge_le μ e ι.prime ι.iso.toRingHom hφ ?_
  have hidx : (⟨ι.prime, ι.fact_prime.out⟩ : Nat.Primes) = ι.primeIndex :=
    Subtype.ext ι.coe_primeIndex.symm
  have hnorm : ‖ι.iso.toRingHom ((P.inverseGainFactor gain loss : ℚ) : ℂ)‖ =
      if ι.primeIndex ∈ P then (ι.prime : ℝ) ^ ⌊gain ι.primeIndex - loss ι.primeIndex⌋ else 1 := by
    simpa only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_ratCast, hidx] using
      PadicAlgCl.norm_ratCast_inverseGainFactor ι.prime P gain loss
  rw [hnorm]
  split_ifs with hp
  · have hp_pos : (0 : ℝ) < ι.prime := by exact_mod_cast ι.fact_prime.out.pos
    have hp_one : (1 : ℝ) ≤ ι.prime := by exact_mod_cast ι.fact_prime.out.one_le
    rw [← Real.rpow_intCast, ← Real.rpow_add hp_pos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp_one
      (by linarith only [Int.floor_le (gain ι.primeIndex - loss ι.primeIndex)])
  · simp

/-- If at every level allowed at `ι`, the lift of `u` satisfies the net-gain Weyl gauge bound at
every finite adelic point, then scaling `u` by `P.inverseGainFactor gain loss` yields an integral
vector of `CMType.twistedLatticeOfIntegralForms` at `ι`. -/
theorem inverseGainFactor_smul_mem_integralVectors_twistedLatticeOfIntegralForms
    {T U : Type*} [One T] [AddCommMonoid U] [Module ℂ U]
    (K : T → Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (χ : ∀ t, K t →* ℂ)
    [∀ t, Fintype (DoubleCoset.Quotient
      ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (K t : Set (finiteAdelicUnitaryGroup E (Fin n))))]
    (lift : ∀ t, U →ₗ[ℂ] (X).algebraicModularFormsOfLevel ρ (K t) (χ t))
    (allowed : T → Nat.Primes → Prop) (ι : PrimePadicIso)
    (P : Finset Nat.Primes) (gain loss : Nat.Primes → ℝ) {u : U}
    (hgauge : ∀ t, allowed t ι.primeIndex → ∀ g,
      weylGauge (N := fun _ ↦ n) ι.iso.toRingHom μ e
        (padicComponents ι.prime fun τ ↦
          ι.iso.toRingHom.comp (ComplexEmbedding.conjugate (Φ.embedding τ)))
        g ((lift t u).val.val g).coords ≤
      if ι.primeIndex ∈ P then (ι.prime : ℝ) ^ (loss ι.primeIndex - gain ι.primeIndex) else 1) :
    letI : ∀ t, NormedAddCommGroup ((X).algebraicModularFormsOfLevel ρ (K t) (χ t)) :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ ((X).algebraicModularFormsOfLevel ρ (K t) (χ t)) :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    ((P.inverseGainFactor gain loss : ℚ) : ℂ) • u ∈
      (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed).integralVectors ι := by
  let _ : ∀ t, NormedAddCommGroup ((X).algebraicModularFormsOfLevel ρ (K t) (χ t)) :=
    fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
  let _ : ∀ t, InnerProductSpace ℂ ((X).algebraicModularFormsOfLevel ρ (K t) (χ t)) :=
    fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
  rw [Φ.mem_integralVectors_twistedLatticeOfIntegralForms_iff μ e K χ lift allowed ι]
  intro t ht
  rw [map_smul]
  exact Φ.inverseGainFactor_smul_mem_integralFormsOfLevel μ e ι P gain loss (hgauge t ht)

end TauCeti.CMType

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)
local notation "Φ" => P.hostCMType (22 * D.e)
local notation "Twists" => MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e)

variable [DecidableEq (InfinitePlace (P.hostField (22 * D.e)))]

/-- The integral ramified source forms of `D` viewed as a subset of `D.ramifiedSourceForms`. -/
def integralRamifiedSubset
    [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
      DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))] :
    Set D.ramifiedSourceForms :=
  {φ | (φ : D.sourceForms) ∈ D.integralRamifiedSourceForms}

/-- A ramified source form lies in `integralRamifiedSubset` iff it is integral at every pair. -/
@[simp]
theorem mem_integralRamifiedSubset_iff
    [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
      DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]
    {φ : D.ramifiedSourceForms} :
    φ ∈ D.integralRamifiedSubset ↔
      ∀ ι : PrimePadicIso,
        (φ : D.sourceForms) ∈ D.integralSourceForms ι.prime ι.iso.toRingHom :=
  ⟨fun h ↦ (D.mem_integralRamifiedSourceForms_iff.mp h).2,
    fun h ↦ D.mem_integralRamifiedSourceForms_iff.mpr ⟨φ.property, h⟩⟩

variable [IsCMField (P.hostField (22 * D.e))]

section TargetLattice

variable {n : ℕ} (μ : InfinitePlace (P.hostField (22 * D.e)) → YoungDiagram)
  (e : InfinitePlace (P.hostField (22 * D.e)) → ℤ)
  [∀ τ, DecidableEq (BoundedSSYT n (μ τ))]
  (blocks : Fin n → ℕ) {U : Type*} [AddCommMonoid U] [Module ℂ U]
  [∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    Fintype (DoubleCoset.Quotient
      ((FramedHermitianSpace.standard (P.hostField (22 * D.e)) (Fin n)).finiteRationalPoints :
        Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n)))
      (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup (P.hostField (22 * D.e)) (Fin n))))]
  (Θ : ∀ ξ : MFoldTwist (P.hostField (22 * D.e)) (D.p₀ * D.p₁ * D.N) (2 ^ D.e),
    U →ₗ[ℂ] (FramedHermitianSpace.standard (P.hostField (22 * D.e))
      (Fin n)).algebraicModularFormsOfLevel ((P.hostCMType (22 * D.e)).schurWeightRep n μ e)
      (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ))

local notation "X" => FramedHermitianSpace.standard E (Fin n)
local notation "ρ" => CMType.schurWeightRep Φ n μ e
local notation "Classes[" ξ "]" => DoubleCoset.Quotient
  (FramedHermitianSpace.finiteRationalPoints X : Set (finiteAdelicUnitaryGroup E (Fin n)))
  (D.chainLevel blocks ξ : Set (finiteAdelicUnitaryGroup E (Fin n)))
local notation "Forms[" ξ "]" =>
  FramedHermitianSpace.algebraicModularFormsOfLevel X ρ
    (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)

/-- The **gauge-based target lattice** of a family `Θ` of lifts into the algebraic modular forms of
weight `(μ, e)` on the standard definite space of rank `n`, at the chain levels `D.chainLevel
blocks ξ` and characters `D.chainLevelChar blocks ξ`, with integrality at each pair `ι` read
through the Weyl gauge `CMType.integralFormsOfLevel` at every finite adelic point. A twist is
allowed at a prime exactly when the norm of its modulus is prime to it. It is an abbreviation so
that the API of `TauCeti.CMType.twistedLatticeOfIntegralForms` applies directly. -/
abbrev integralChainTargetLattice :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    TwistedLattice (fun ξ : Twists ↦ Forms[ξ]) (Classes[1] × ∀ τ, BoundedSSYT n (μ τ)) U :=
  (Φ).twistedLatticeOfIntegralForms μ e (D.chainLevel blocks) (D.chainLevelChar blocks) Θ
    fun ξ ℓ ↦ ξ.AllowedAt ℓ

/-- A vector is integral at `ι` in `integralChainTargetLattice` exactly when its lift at every
`m`-fold twist allowed at `ι.primeIndex` is an integral form at `ι`. -/
theorem mem_integralVectors_integralChainTargetLattice_iff (ι : PrimePadicIso) {u : U} :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    u ∈ (D.integralChainTargetLattice μ e blocks Θ).integralVectors ι ↔
      ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex →
        Θ ξ u ∈ (Φ).integralFormsOfLevel μ e ι.prime ι.iso.toRingHom
          (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ) :=
  (Φ).mem_integralVectors_twistedLatticeOfIntegralForms_iff μ e (D.chainLevel blocks)
    (D.chainLevelChar blocks) Θ _ ι

/-- The conjugate squared norm in `integralChainTargetLattice` is the sum over the trivial-twist
classes of the Gram norms of the conjugated Weyl coordinates of `Θ 1 u`. -/
theorem integralChainTargetLattice_normSqAt (σ : ℂ ≃+* ℂ) (u : U) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    let value : Classes[1] → (∀ τ, BoundedSSYT n (μ τ)) → ℂ :=
      fun q A ↦ σ (((Θ 1 u).val.val q.out).coords A)
    (D.integralChainTargetLattice μ e blocks Θ).normSqAt σ u =
      ∑ q, (star (value q) ⬝ᵥ (prodGramMatrix ℂ (fun _ ↦ n) μ *ᵥ value q)).re :=
  (Φ).twistedLatticeOfIntegralForms_normSqAt μ e (D.chainLevel blocks)
    (D.chainLevelChar blocks) Θ _ σ u

/-- If at every `m`-fold twist allowed at `ι.primeIndex`, the lift `Θ ξ u` has Weyl gauge at most
`ι.prime ^ (loss ι.primeIndex - D.primeGain ι.primeIndex)` at every finite adelic point, and
`loss` is nonpositive outside `D.normalizationPrimes`, then scaling `u` by `D.inverseGainFactor
loss` produces an integral vector of `integralChainTargetLattice` at `ι`. -/
theorem inverseGainFactor_smul_mem_integralVectors_integralChainTargetLattice
    (loss : Nat.Primes → ℝ) (ι : PrimePadicIso) {u : U}
    (hloss_out : ι.primeIndex ∉ D.normalizationPrimes → loss ι.primeIndex ≤ 0)
    (hgauge : ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex → ∀ g,
      weylGauge (N := fun _ ↦ n) ι.iso.toRingHom μ e
        (padicComponents ι.prime fun τ ↦
          ι.iso.toRingHom.comp (ComplexEmbedding.conjugate ((Φ).embedding τ)))
        g ((Θ ξ u).val.val g).coords ≤
      (ι.prime : ℝ) ^ (loss ι.primeIndex - D.primeGain ι.primeIndex)) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    ((D.inverseGainFactor loss : ℚ) : ℂ) • u ∈
      (D.integralChainTargetLattice μ e blocks Θ).integralVectors ι := by
  let _ : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
    (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  let _ : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
    (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  rw [D.inverseGainFactor_def]
  refine (Φ).inverseGainFactor_smul_mem_integralVectors_twistedLatticeOfIntegralForms μ e
    (D.chainLevel blocks) (D.chainLevelChar blocks) Θ (fun ξ ℓ ↦ ξ.AllowedAt ℓ) ι
    (insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁)) D.primeGain loss
    fun ξ hξ g ↦ ?_
  have hg := hgauge ξ hξ g
  split_ifs with hp
  · exact hg
  · have hns : ι.primeIndex ∉ smallNonsplitPrimes P.d D.x₁ :=
      fun h ↦ hp (Finset.mem_insert_of_mem h)
    have hp' : ι.primeIndex ∉ D.normalizationPrimes := fun h ↦
      hp (Finset.mem_insert.mpr ((D.mem_normalizationPrimes.mp h).imp Subtype.ext id))
    have hgain0 : D.primeGain ι.primeIndex = 0 :=
      D.primeGain_eq_zero_of_notMem_smallNonsplitPrimes hns
    have hp_one : (1 : ℝ) ≤ ι.prime := by exact_mod_cast ι.fact_prime.out.one_le
    exact hg.trans (Real.rpow_le_one_of_one_le_of_nonpos hp_one
      (by linarith only [hgain0, hloss_out hp']))

/-- **Index bound for gain-normalized images in the gauge target lattice.** Let `f s` (`s ∈ t`) be
linear maps from `D.ramifiedSourceForms` to `U`, and let `loss : ℕ → ℝ≥0` be a local divisibility
error vanishing outside `D.normalizationPrimes` whose finite `log p`-weighted sums are at most
`u_E = f * (x * b) * (log b)^3`. If at each `s ∈ t` and each pair `ι`, a submodule `S` of
`D.ramifiedSourceForms` has colength dividing `ι.prime ^ j` inside a submodule `M` containing
`D.integralRamifiedSubset` with `j ≤ loss ι.prime * finrank ℂ D.sourceForms` and satisfies the
net-gain Weyl gauge bound on every allowed lift `Θ ξ (f s φ)`, then any finite family drawn from
the images of `D.integralRamifiedSubset` under `((D.inverseGainFactor loss : ℚ) : ℂ) • f s`
(`s ∈ t`) has index at most `#t * finrank ℂ D.ramifiedSourceForms * (2 * u_E)` in
`D.integralChainTargetLattice`. -/
theorem indexLe_of_mem_image_inverseGainFactor_integralChainTargetLattice
    [∀ τ : InfinitePlace (P.hostField (22 * D.e)),
      DecidableEq (BoundedSSYT ((3 : ℕ) ^ D.e' + 1 - 2 ^ D.e) (D.sourceWeightDiagram τ))]
    {κ I : Type*} [Fintype I] [DecidableEq I]
    (t : Finset κ) (f : κ → D.ramifiedSourceForms →ₗ[ℂ] U)
    (loss : ℕ → ℝ≥0) {y : I → U}
    (hloss_out : ∀ p : Nat.Primes, p ∉ D.normalizationPrimes → loss p.val = 0)
    (hbudget : ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) →
      ∑ p ∈ A, (loss p : ℝ) * log p ≤
        (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log (D.b : ℝ) ^ 3)
    (hlocal : ∀ s ∈ t, ∀ ι : PrimePadicIso,
      ∃ (M S : Submodule ι.integers D.ramifiedSourceForms) (j : ℕ),
        D.integralRamifiedSubset ⊆ M ∧
        (j : ℝ) ≤ (loss ι.prime : ℝ) * finrank ℂ D.sourceForms ∧
        M.ColengthDvd S ((ι.prime : ι.integers) ^ j) ∧
        ∀ φ ∈ S, ∀ ξ : Twists, ξ.AllowedAt ι.primeIndex → ∀ g,
          weylGauge (N := fun _ ↦ n) ι.iso.toRingHom μ e
            (padicComponents ι.prime fun τ ↦
              ι.iso.toRingHom.comp (ComplexEmbedding.conjugate ((Φ).embedding τ)))
            g ((Θ ξ (f s φ)).val.val g).coords ≤
          (ι.prime : ℝ) ^ ((loss ι.prime : ℝ) - D.primeGain ι.primeIndex))
    (hy : ∀ i, ∃ s ∈ t,
      y i ∈ (((D.inverseGainFactor (fun p ↦ (loss p.val : ℝ)) : ℚ) : ℂ) • f s) ''
        D.integralRamifiedSubset) :
    letI : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
      (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    letI : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
      (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
    PrimePadicIso.IndexLe (D.integralChainTargetLattice μ e blocks Θ).integralVectors y
      ((t.card : ℝ) * finrank ℂ D.ramifiedSourceForms *
        (2 * ((Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) *
          log (D.b : ℝ) ^ 3))) := by
  let _ : ∀ ξ : Twists, NormedAddCommGroup Forms[ξ] := fun ξ ↦
    (X).levelClassNormedAddCommGroup ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  let _ : ∀ ξ : Twists, InnerProductSpace ℂ Forms[ξ] := fun ξ ↦
    (X).levelClassInnerProductSpace ρ (D.chainLevel blocks ξ) (D.chainLevelChar blocks ξ)
  let uE : ℝ := (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ : ℝ) * ((x : ℝ) * D.b) * log (D.b : ℝ) ^ 3
  have hsum : ∑ _ ∈ t, (finrank ℂ D.ramifiedSourceForms : ℝ) * (2 * uE) =
      (t.card : ℝ) * finrank ℂ D.ramifiedSourceForms * (2 * uE) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [← hsum]
  have hy' : ∀ i, y i ∈ ⋃ s ∈ t,
      (((D.inverseGainFactor (fun p ↦ (loss p.val : ℝ)) : ℚ) : ℂ) • f s) ''
        D.integralRamifiedSubset := fun i ↦ by
    obtain ⟨s, hs, h⟩ := hy i
    exact Set.mem_iUnion₂.mpr ⟨s, hs, h⟩
  refine PrimePadicIso.indexLe_of_mem_biUnion_image_of_colengthDvd
    (L := (D.integralChainTargetLattice μ e blocks Θ).integralVectors)
    (A := fun _ ↦ D.integralRamifiedSubset) t
    (fun s ↦ ((D.inverseGainFactor (fun p ↦ (loss p.val : ℝ)) : ℚ) : ℂ) • f s)
    (fun _ p ↦ loss p * finrank ℂ D.sourceForms)
    (fun _ _ A hA ↦ ?_) (fun s hs ι ↦ ?_) hy'
  · have hdim : (finrank ℂ D.sourceForms : ℝ) ≤ 2 * finrank ℂ D.ramifiedSourceForms := by
      exact_mod_cast D.finrank_sourceForms_le_two_mul_finrank_ramifiedSourceForms
    have huE : 0 ≤ uE := by
      have hb : (1 : ℝ) ≤ D.b := by
        obtain ⟨hx, hx₁⟩ := D.x_le_x₁_and_x₁_le_b
        exact_mod_cast (by decide : 1 ≤ 3 ^ 8).trans
          (D.three_pow_eight_le_cutoff.trans (hx.trans hx₁))
      exact mul_nonneg (by positivity) (pow_nonneg (log_nonneg hb) 3)
    calc ∑ p ∈ A, ((loss p * finrank ℂ D.sourceForms : ℝ≥0) : ℝ) * log p
        = (finrank ℂ D.sourceForms : ℝ) * ∑ p ∈ A, (loss p : ℝ) * log p := by
          rw [mul_sum]
          exact sum_congr rfl fun p _ ↦ by push_cast; ring
      _ ≤ (finrank ℂ D.sourceForms : ℝ) * uE :=
          mul_le_mul_of_nonneg_left (hbudget A hA) (Nat.cast_nonneg _)
      _ ≤ (2 * finrank ℂ D.ramifiedSourceForms : ℝ) * uE :=
          mul_le_mul_of_nonneg_right hdim huE
      _ = (finrank ℂ D.ramifiedSourceForms : ℝ) * (2 * uE) := by ring
  · obtain ⟨M, S, j, hM, hj, hcol, hgauge⟩ := hlocal s hs ι
    refine ⟨M, hM, j, by simpa only [NNReal.coe_mul, NNReal.coe_natCast] using hj,
      hcol.mono le_rfl fun φ hφ ↦ ?_⟩
    rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, LinearMap.smul_apply]
    refine D.inverseGainFactor_smul_mem_integralVectors_integralChainTargetLattice μ e blocks Θ
      (fun p ↦ (loss p.val : ℝ)) ι (fun hp ↦ ?_) (fun ξ hξ g ↦ ?_)
    · rw [hloss_out _ hp]; simp
    · simpa only [PrimePadicIso.coe_primeIndex] using hgauge φ hφ ξ hξ g

end TargetLattice

end TauCeti.OneSidedBound.AdmissibleData
