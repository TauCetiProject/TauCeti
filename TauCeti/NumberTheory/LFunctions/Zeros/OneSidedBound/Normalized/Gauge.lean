/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.ColengthDvd
public import TauCeti.NumberTheory.Height.IndexOverPairs
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.GainFactor
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.TwistedLattice
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Normalized.Index
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrimeAdicGain
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AlgebraicModularForm.IntegralForms.GaugeCoord

/-!
# Prime-gain normalization for Weyl-gauge integral modular forms

Multiplying an algebraic modular form whose Weyl gauge at every finite adelic point is bounded by
`p ^ (loss p - gain p)` on a finite set `P` of primes (and by `1` outside `P`) by the rational
factor `P.inverseGainFactor gain loss` produces an integral form in `CMType.integralFormsOfLevel`.
Reading the Weyl gauge at a prime-adic isomorphism `ι` as the supremum of `‖ι.iso z‖` over the
`ι.iso.symm`-pulled-back translated Weyl coordinates `z` (`CMType.weylGaugeCoord`) reduces this
integrality directly to `PrimePadicIso` scalar normalization (`PrimeAdicGain`), and the
corresponding twisted-lattice integrality and logarithmic index bounds then follow from
`TwistedLattice.inverseGainFactor_smul_mem_integralVectors` and
`TwistedLattice.indexLe_of_mem_image_inverseGainFactor`.

## Main results

* `TauCeti.CMType.inverseGainFactor_smul_mem_integralFormsOfLevel`: scaling a form with a net-gain
  gauge bound by `P.inverseGainFactor gain loss` yields an integral form.
* `TauCeti.CMType.inverseGainFactor_smul_mem_integralVectors_twistedLatticeOfIntegralForms`:
  corresponding integrality of vectors in `CMType.twistedLatticeOfIntegralForms`.
* `TauCeti.CMType.indexLe_of_mem_image_inverseGainFactor_twistedLatticeOfIntegralForms`:
  logarithmic index bound for gain-normalized images in `CMType.twistedLatticeOfIntegralForms`.

## Provenance

The gauge-based prime-gain integrality and index bounds follow
`New.Data.normalizedPoincare_mem_integralVectors` and
`New.Data.indexLe_of_mem_image_normalizedPoincare` of `New/Reduction/ShortAndEnough.lean` in
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic,
PBC) at revision `72fead102f663d5c7a407964a13dc0cf9d977207`.
-/

public section
noncomputable section

open Finset Matrix NumberField Real TauCeti.DualWeylModule TauCeti.finiteAdelicUnitaryGroup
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
  refine (Φ.mem_integralFormsOfLevel_iff_forall_weylGaugeCoord_mem_integers μ e ι).2 fun ⟨g, A⟩ ↦ ?_
  have hB : 0 ≤ if ι.primeIndex ∈ P then
      (ι.prime : ℝ) ^ (loss ι.primeIndex - gain ι.primeIndex) else 1 := by
    split_ifs <;> positivity
  have hA := (Φ.weylGauge_le_iff_forall_norm_weylGaugeCoord_le μ e ι φ g hB).1 (hφ g) A
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  exact ι.inverseGainFactor_mul_mem_integers_of_norm_le_ite P gain loss hA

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
  have hB : 0 ≤ if ι.primeIndex ∈ P then
      (ι.prime : ℝ) ^ (loss ι.primeIndex - gain ι.primeIndex) else 1 := by
    split_ifs <;> positivity
  refine TwistedLattice.inverseGainFactor_smul_mem_integralVectors
    (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed) ι (fun _ ↦ Φ.weylGaugeCoord μ e ι)
    (fun t ht _ hz ↦
      (Φ.mem_integral_twistedLatticeOfIntegralForms_iff μ e K χ lift allowed t ι ht).2
        ((Φ.mem_integralFormsOfLevel_iff_forall_weylGaugeCoord_mem_integers μ e ι).2 hz))
    P gain loss fun t ht p ↦ ?_
  rw [Φ.twistedLatticeOfIntegralForms_allowed] at ht
  rw [Φ.twistedLatticeOfIntegralForms_lift]
  exact (Φ.weylGauge_le_iff_forall_norm_weylGaugeCoord_le μ e ι _ p.1 hB).1 (hgauge t ht p.1) p.2

/-- Bound the index of a family of gain-normalized images in `CMType.twistedLatticeOfIntegralForms`
by charging a uniform logarithmic budget `B` once per selected map `f k` (`k ∈ s`), when on each
local witness submodule `N` of colength dividing `ι.prime ^ j` with `j ≤ exp ι.prime`, where the
finite `log p`-weighted sums of `exp` over primes are at most `B`, every allowed lift satisfies the
net-gain Weyl gauge bound. -/
theorem indexLe_of_mem_image_inverseGainFactor_twistedLatticeOfIntegralForms
    {T U V κ I : Type*} [One T] [Fintype I] [DecidableEq I]
    [AddCommMonoid U] [Module ℂ U] [AddCommMonoid V] [Module ℂ V]
    (K : T → Subgroup (finiteAdelicUnitaryGroup E (Fin n))) (χ : ∀ t, K t →* ℂ)
    [∀ t, Fintype (DoubleCoset.Quotient
      ((X).finiteRationalPoints : Set (finiteAdelicUnitaryGroup E (Fin n)))
      (K t : Set (finiteAdelicUnitaryGroup E (Fin n))))]
    (lift : ∀ t, V →ₗ[ℂ] (X).algebraicModularFormsOfLevel ρ (K t) (χ t))
    (allowed : T → Nat.Primes → Prop)
    (s : Finset κ) (f : κ → U →ₗ[ℂ] V) (A : Set U) (P : Finset Nat.Primes)
    (gain loss : Nat.Primes → ℝ) (exp : ℕ → ℝ≥0) {B : ℝ} {y : I → V}
    (hbudget : ∀ Q : Finset ℕ, (∀ p ∈ Q, p.Prime) → ∑ p ∈ Q, (exp p : ℝ) * log p ≤ B)
    (hlocal : ∀ k ∈ s, ∀ ι : PrimePadicIso,
      ∃ (M N : Submodule ι.integers U) (j : ℕ),
        A ⊆ M ∧ (j : ℝ) ≤ exp ι.prime ∧
        M.ColengthDvd N ((ι.prime : ι.integers) ^ j) ∧
        ∀ u ∈ N, ∀ t, allowed t ι.primeIndex → ∀ g,
          weylGauge (N := fun _ ↦ n) ι.iso.toRingHom μ e
            (padicComponents ι.prime fun τ ↦
              ι.iso.toRingHom.comp (ComplexEmbedding.conjugate (Φ.embedding τ)))
            g ((lift t (f k u)).val.val g).coords ≤
          if ι.primeIndex ∈ P then (ι.prime : ℝ) ^ (loss ι.primeIndex - gain ι.primeIndex) else 1)
    (hy : ∀ i, y i ∈ ⋃ k ∈ s, (((P.inverseGainFactor gain loss : ℚ) : ℂ) • f k) '' A) :
    letI : ∀ t, NormedAddCommGroup ((X).algebraicModularFormsOfLevel ρ (K t) (χ t)) :=
      fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
    letI : ∀ t, InnerProductSpace ℂ ((X).algebraicModularFormsOfLevel ρ (K t) (χ t)) :=
      fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
    PrimePadicIso.IndexLe
      (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed).integralVectors y
      ((s.card : ℝ) * B) := by
  let _ : ∀ t, NormedAddCommGroup ((X).algebraicModularFormsOfLevel ρ (K t) (χ t)) :=
    fun t ↦ (X).levelClassNormedAddCommGroup ρ (K t) (χ t)
  let _ : ∀ t, InnerProductSpace ℂ ((X).algebraicModularFormsOfLevel ρ (K t) (χ t)) :=
    fun t ↦ (X).levelClassInnerProductSpace ρ (K t) (χ t)
  refine TwistedLattice.indexLe_of_mem_image_inverseGainFactor
    (Φ.twistedLatticeOfIntegralForms μ e K χ lift allowed) (fun ι _ ↦ Φ.weylGaugeCoord μ e ι)
    (fun t ι ht _ hz ↦
      (Φ.mem_integral_twistedLatticeOfIntegralForms_iff μ e K χ lift allowed t ι ht).2
        ((Φ.mem_integralFormsOfLevel_iff_forall_weylGaugeCoord_mem_integers μ e ι).2 hz))
    s f A P gain loss exp hbudget (fun k hk ι ↦ ?_) hy
  obtain ⟨M, N, j, hM, hj, hcol, hgauge⟩ := hlocal k hk ι
  have hB : 0 ≤ if ι.primeIndex ∈ P then
      (ι.prime : ℝ) ^ (loss ι.primeIndex - gain ι.primeIndex) else 1 := by
    split_ifs <;> positivity
  refine ⟨M, N, hM, j, hj, hcol, fun u hu t ht p ↦ ?_⟩
  rw [Φ.twistedLatticeOfIntegralForms_allowed] at ht
  rw [Φ.twistedLatticeOfIntegralForms_lift]
  exact (Φ.weylGauge_le_iff_forall_norm_weylGaugeCoord_le μ e ι _ p.1 hB).1
    (hgauge u hu t ht p.1) p.2

end TauCeti.CMType
