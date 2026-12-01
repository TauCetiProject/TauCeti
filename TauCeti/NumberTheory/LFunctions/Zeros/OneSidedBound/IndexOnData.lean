/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.ColengthDvd
public import TauCeti.NumberTheory.Height.IndexOverPairs
public import TauCeti.NumberTheory.Height.LatticeOverPairs.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.DivisibilityNormalization
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.NormalizedIndex
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget

/-!
# The index of normalized translates on admissible data

The local theta-lift estimates use the same exponent `loss − gain` at every prime. On
admissible data both terms vanish off the primes in the normalization product. Thus the same
coordinate bound gives integrality on the colength witness submodule for each translate and
embedding there. At the supported primes the scalar uses the floor of the gain minus the loss
and brings the witness coordinates within the integral norm bound. The total logarithmic cost
is charged once per translate, using the rank in the colength estimate.

The index bounds for one translate and for a family follow
`New.Data.indexLe_of_mem_image_normalizedPoincare` and `New.Data.indexLe_normalizedPoincare`
in [lsernau/grh-lean, `New/Reduction/ShortAndEnough.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean
-/

public section

open Finset Real
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

/-- On admissible data, bounds for the colength of a common source submodule and for the
net loss on every allowed lift give the index bound for families of normalized translates.
The logarithmic budget uses the supplied rank `R` of the local colength bound. The local
estimate has the same formula at every prime; no separate loss budget, rounding support,
or inequality on the cutoffs is required. -/
theorem indexLe_of_mem_image_inverseGainFactor
    {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    {T C U V K I : Type*} [One T] [Fintype C] [Fintype I] [DecidableEq I]
    [AddCommMonoid U] [Module ℂ U] [AddCommMonoid V] [Module ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) {J : T → Type*} (coord : ∀ t, S t →ₗ[ℂ] (J t → ℂ))
    (hint : ∀ t (ι : PrimePadicIso) (ht : L.allowed t ι.primeIndex) (z : S t),
      (∀ j, coord t z j ∈ ι.integers) → z ∈ L.integral t ι ht)
    (s : Finset K) (f : K → U →ₗ[ℂ] V) (X : Set U) (loss : ℕ → ℝ≥0) {R : ℕ} {y : I → V}
    (hloss : ∀ p : ℕ, p.Prime → (loss p : ℝ) ≤ allowedLoss P.d D.x₁ (2 ^ D.e) D.N
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ) (x * D.b) D.b p)
    (hlocal : ∀ k ∈ s, ∀ ι : PrimePadicIso, ∃ M N : Submodule ι.integers U,
      X ⊆ M ∧ ∃ n : ℕ, (n : ℝ) ≤ (loss ι.prime : ℝ) * R ∧
        M.ColengthDvd N ((ι.prime : ι.integers) ^ n) ∧
        ∀ u ∈ N, ∀ t, L.allowed t ι.primeIndex → ∀ j,
          ‖ι.iso (coord t (L.lift t (f k u)) j)‖ ≤
            (ι.prime : ℝ) ^ ((loss ι.prime : ℝ) - D.primeGain ι.primeIndex))
    (hy : ∀ i, y i ∈ ⋃ k ∈ s, (((D.inverseGainFactor (fun p ↦ loss p.val) : ℚ) : ℂ) • f k) '' X) :
    PrimePadicIso.IndexLe L.integralVectors y
      ((s.card : ℝ) * ((R : ℝ) *
        (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * (x * D.b : ℕ) * log D.b ^ 3))) := by
  let B := insert (⟨D.N, D.prime_N⟩ : Nat.Primes) (smallNonsplitPrimes P.d D.x₁)
  refine L.indexLe_of_mem_image_inverseGainFactor_of_le_allowedLoss coord hint s f X
    B D.primeGain loss P.d D.sixty_four_le_log_b D.log_x₁_pow_le D.chainLength_sq_le
    (by simpa using D.log_levelPrime_le) hloss ?_
    (by simpa only [B, D.inverseGainFactor_def] using hy)
  intro k hk ι
  -- Off the normalizing support neither the loss allowance nor the gain contributes.
  obtain ⟨M, N, hX, n, hn, hcol, htest⟩ := hlocal k hk ι
  refine ⟨M, N, hX, n, hn, hcol, fun u hu t ht j ↦ ?_⟩
  by_cases hi : ι.primeIndex ∈ B
  · simpa only [ite_eq_left hi] using htest u hu t ht j
  · have hs : ι.primeIndex ∉ smallNonsplitPrimes P.d D.x₁ := fun h ↦
      hi (mem_insert_of_mem h)
    have hN : ι.prime ≠ D.N := fun h ↦
      hi (mem_insert.mpr (Or.inl (Subtype.ext (ι.coe_primeIndex.trans h))))
    have hp := (notMem_smallNonsplitPrimes.mp hs).symm
    rw [PrimePadicIso.coe_primeIndex] at hp
    have hl : (loss ι.prime : ℝ) = 0 := le_antisymm
      ((hloss ι.prime ι.fact_prime.out).trans_eq (allowedLoss_eq_zero P.d _ _ _ _ hN hp))
      (NNReal.coe_nonneg _)
    simpa only [ite_eq_right hi, hl, D.primeGain_eq_zero_of_notMem_smallNonsplitPrimes hs,
      sub_zero, rpow_zero] using htest u hu t ht j

/-- If the colength rank is at most twice the dimension of the ramified source `U`,
use twice that dimension in the logarithmic index budget for normalized translates. -/
theorem indexLe_of_mem_image_inverseGainFactor_of_le_two_mul_finrank
    {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)
    {T C U V K I : Type*} [One T] [Fintype C] [Fintype I] [DecidableEq I]
    [AddCommMonoid U] [Module ℂ U] [AddCommMonoid V] [Module ℂ V]
    {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) {J : T → Type*} (coord : ∀ t, S t →ₗ[ℂ] (J t → ℂ))
    (hint : ∀ t (ι : PrimePadicIso) (ht : L.allowed t ι.primeIndex) (z : S t),
      (∀ j, coord t z j ∈ ι.integers) → z ∈ L.integral t ι ht)
    (s : Finset K) (f : K → U →ₗ[ℂ] V) (X : Set U) (loss : ℕ → ℝ≥0) {R : ℕ} {y : I → V}
    (hR : R ≤ 2 * Module.finrank ℂ U)
    (hloss : ∀ p : ℕ, p.Prime → (loss p : ℝ) ≤ allowedLoss P.d D.x₁ (2 ^ D.e) D.N
      (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ) (x * D.b) D.b p)
    (hlocal : ∀ k ∈ s, ∀ ι : PrimePadicIso, ∃ M N : Submodule ι.integers U,
      X ⊆ M ∧ ∃ n : ℕ, (n : ℝ) ≤ (loss ι.prime : ℝ) * R ∧
        M.ColengthDvd N ((ι.prime : ι.integers) ^ n) ∧
        ∀ u ∈ N, ∀ t, L.allowed t ι.primeIndex → ∀ j,
          ‖ι.iso (coord t (L.lift t (f k u)) j)‖ ≤
            (ι.prime : ℝ) ^ ((loss ι.prime : ℝ) - D.primeGain ι.primeIndex))
    (hy : ∀ i, y i ∈ ⋃ k ∈ s, (((D.inverseGainFactor (fun p ↦ loss p.val) : ℚ) : ℂ) • f k) '' X) :
    PrimePadicIso.IndexLe L.integralVectors y
      ((s.card : ℝ) * ((2 * Module.finrank ℂ U) *
        (Fintype.card (ZMod (P.q₁ (22 * D.e)))ˣ * (x * D.b : ℕ) * log D.b ^ 3))) := by
  apply (D.indexLe_of_mem_image_inverseGainFactor L coord hint s f X loss hloss hlocal hy).mono
  gcongr
  exact_mod_cast hR

end TauCeti.OneSidedBound.AdmissibleData
