/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.ColengthDvd
public import TauCeti.NumberTheory.Height.IndexOverPairs
public import TauCeti.NumberTheory.Height.LatticeOverPairs.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AllowedLoss
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.GainFactor
import TauCeti.NumberTheory.Height.ColengthIndex
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrimeAdicGain

/-!
# Index of prime-gain normalized images

For each translate and each prime-adic embedding, suppose that a single source submodule of
controlled colength satisfies the net gain bound on the coordinates of every allowed lift.
The rational inverse gain factor carries this submodule into the integral vectors of the
whole twisted lattice. The logarithmic cost is then charged once per translate, not once
per vector or per twist.

The local integrality test adapts `New.Data.normalizedPoincare_mem_integralVectors`, and the
index estimate corresponds to `New.Data.indexLe_of_mem_image_normalizedPoincare` in
[lsernau/grh-lean, `New/Reduction/ShortAndEnough.lean`][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean
-/

public section

open Finset
open scoped NNReal

namespace TauCeti.TwistedLattice

variable {T C U V κ I : Type*} [One T] [Fintype C] [Fintype I] [DecidableEq I]
  [AddCommMonoid U] [Module ℂ U] [AddCommMonoid V] [Module ℂ V]
  {S : T → Type*} [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
  {J : T → Type*}

/-- A vector becomes integral at every allowed twist after scaling by the inverse gain factor
if its coordinates satisfy the net gain bound at a prime in `P`, or already have local norm at
most one at a prime outside `P`. The coordinate test need only suffice for integrality. -/
theorem inverseGainFactor_smul_mem_integralVectors (L : TwistedLattice S C V) (ι : PrimePadicIso)
    (coord : ∀ t, S t →ₗ[ℂ] (J t → ℂ))
    (hint : ∀ t (ht : L.allowed t ι.primeIndex) (z : S t),
      (∀ j, coord t z j ∈ ι.integers) → z ∈ L.integral t ι ht)
    (P : Finset Nat.Primes) (gain loss : Nat.Primes → ℝ) {v : V}
    (hnorm : ∀ t, L.allowed t ι.primeIndex → ∀ j,
      ‖ι.iso (coord t (L.lift t v) j)‖ ≤
        if ι.primeIndex ∈ P then (ι.prime : ℝ) ^ (loss ι.primeIndex - gain ι.primeIndex) else 1) :
    ((P.inverseGainFactor gain loss : ℚ) : ℂ) • v ∈ L.integralVectors ι := by
  apply (L.mem_integralVectors_iff ι).mpr
  intro t ht
  apply hint t ht
  intro j
  have hj := hnorm t ht j
  simp only [map_smul, Pi.smul_apply, smul_eq_mul]
  have hidx : (⟨ι.prime, ι.fact_prime.out⟩ : Nat.Primes) = ι.primeIndex :=
    Subtype.ext ι.coe_primeIndex.symm
  by_cases hp : ι.primeIndex ∈ P
  · apply ι.inverseGainFactor_mul_mem_integers_of_norm_le P gain loss
    · rw [hidx]
      exact fun h ↦ (h hp).elim
    · simpa only [hidx, ite_eq_left hp] using hj
  · apply (ι.inverseGainFactor_mul_mem_integers_iff P gain loss).mpr
    simpa only [hidx, ite_eq_right hp] using hj

/-- Bound the index of a family drawn from gain-normalized images by charging the common
logarithmic budget once per selected map. The local colength witness may depend on the map and
embedding, but it must work for all the allowed lifts at that embedding. Outside the normalizing
product the coordinates must already be integral on the witness submodule. -/
theorem indexLe_of_mem_image_inverseGainFactor (L : TwistedLattice S C V)
    (coord : ∀ t, S t →ₗ[ℂ] (J t → ℂ))
    (hint : ∀ t (ι : PrimePadicIso) (ht : L.allowed t ι.primeIndex) (z : S t),
      (∀ j, coord t z j ∈ ι.integers) → z ∈ L.integral t ι ht)
    (s : Finset κ) (f : κ → U →ₗ[ℂ] V) (X : Set U) (P : Finset Nat.Primes)
    (gain loss : Nat.Primes → ℝ) (e : ℕ → ℝ≥0) {B : ℝ} {y : I → V}
    (hbudget : ∀ A : Finset ℕ, (∀ p ∈ A, p.Prime) → ∑ p ∈ A, (e p : ℝ) * Real.log p ≤ B)
    (hlocal : ∀ k ∈ s, ∀ ι : PrimePadicIso, ∃ M N : Submodule ι.integers U,
      X ⊆ M ∧ ∃ n : ℕ, (n : ℝ) ≤ e ι.prime ∧
        M.ColengthDvd N ((ι.prime : ι.integers) ^ n) ∧
        ∀ x ∈ N, ∀ t, L.allowed t ι.primeIndex → ∀ j,
          ‖ι.iso (coord t (L.lift t (f k x)) j)‖ ≤
            if ι.primeIndex ∈ P then (ι.prime : ℝ) ^ (loss ι.primeIndex - gain ι.primeIndex) else 1)
    (hy : ∀ i, y i ∈ ⋃ k ∈ s, (((P.inverseGainFactor gain loss : ℚ) : ℂ) • f k) '' X) :
    PrimePadicIso.IndexLe L.integralVectors y ((s.card : ℝ) * B) := by
  classical
  have hsum : ∑ _ ∈ s, B = (s.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [← hsum]
  apply PrimePadicIso.indexLe_of_mem_biUnion s (d := fun _ ↦ B) _ hy
  intro k hk K _ _ z hz
  apply PrimePadicIso.indexLe_of_colengthDvd e hbudget
  intro ι
  obtain ⟨M, N, hX, n, hn, hcol, htest⟩ := hlocal k hk ι
  let F := (((P.inverseGainFactor gain loss : ℚ) : ℂ) • f k).restrictScalars ι.integers
  refine ⟨M.map F, fun i ↦ ?_, n, hn, hcol.map F le_sup_left ?_⟩
  · change z i ∈ (↑(M.map F) : Set V)
    simpa only [Submodule.map_coe, F, LinearMap.coe_restrictScalars] using Set.image_mono hX (hz i)
  · rw [Submodule.map_le_iff_le_comap]
    intro x hx
    simpa only [Submodule.mem_comap, F, LinearMap.restrictScalars_apply, LinearMap.smul_apply] using
      L.inverseGainFactor_smul_mem_integralVectors ι coord (fun t ↦ hint t ι) P gain loss
        (htest x hx)

/-- With the allowed losses of a theta-lift chain, the index of a family of normalized images
is at most the number of translates times `R · F · (xb) · (log b)³`. Here `F` counts places,
and `R` is the rank factor in the local colength estimate. For a ramified source of at least
half the full source dimension, one can use twice the ramified dimension for `R`. -/
theorem indexLe_of_mem_image_inverseGainFactor_of_le_allowedLoss (L : TwistedLattice S C V)
    (coord : ∀ t, S t →ₗ[ℂ] (J t → ℂ))
    (hint : ∀ t (ι : PrimePadicIso) (ht : L.allowed t ι.primeIndex) (z : S t),
      (∀ j, coord t z j ∈ ι.integers) → z ∈ L.integral t ι ht)
    (s : Finset κ) (f : κ → U →ₗ[ℂ] V) (X : Set U) (P : Finset Nat.Primes)
    (gain : Nat.Primes → ℝ) (loss : ℕ → ℝ≥0) (d : ℕ) [Fact d.Prime]
    {x₁ m N F x b R : ℕ} {y : I → V}
    (hb : 64 ≤ Real.log b) (hscale : Real.log x₁ ^ 6 ≤ Real.log b) (hm : m ^ 2 ≤ 4 * x)
    (hN : Real.log N ≤ 30 * m * Real.log b)
    (hloss : ∀ p : ℕ, p.Prime → (loss p : ℝ) ≤ OneSidedBound.allowedLoss d x₁ m N F (x * b) b p)
    (hlocal : ∀ k ∈ s, ∀ ι : PrimePadicIso, ∃ M N₀ : Submodule ι.integers U,
      X ⊆ M ∧ ∃ n : ℕ, (n : ℝ) ≤ (loss ι.prime : ℝ) * R ∧
        M.ColengthDvd N₀ ((ι.prime : ι.integers) ^ n) ∧
        ∀ v ∈ N₀, ∀ t, L.allowed t ι.primeIndex → ∀ j,
          ‖ι.iso (coord t (L.lift t (f k v)) j)‖ ≤
            if ι.primeIndex ∈ P then
              (ι.prime : ℝ) ^ ((loss ι.prime : ℝ) - gain ι.primeIndex) else 1)
    (hy : ∀ i, y i ∈ ⋃ k ∈ s,
      (((P.inverseGainFactor gain (fun p ↦ loss p.val) : ℚ) : ℂ) • f k) '' X) :
    PrimePadicIso.IndexLe L.integralVectors y
      ((s.card : ℝ) * ((R : ℝ) * ((F : ℝ) * (x * b : ℕ) * Real.log b ^ 3))) := by
  refine L.indexLe_of_mem_image_inverseGainFactor coord hint s f X P gain (fun p ↦ loss p.val)
    (fun p ↦ loss p * R) ?_ ?_ hy
  · intro A hA
    have h := OneSidedBound.sum_allowedLoss_mul_log_le d A (f := F) hb hscale hm hN
    calc
      _ = (R : ℝ) * ∑ p ∈ A, (loss p : ℝ) * Real.log p := by
        rw [mul_sum]
        exact sum_congr rfl fun p _ ↦ by push_cast; ring
      _ ≤ _ := by
        gcongr (R : ℝ) * ?_
        exact le_trans (sum_le_sum fun p hp ↦
          mul_le_mul_of_nonneg_right (hloss p (hA p hp)) (Real.log_natCast_nonneg p)) h
  · simpa only [PrimePadicIso.coe_primeIndex, NNReal.coe_mul, NNReal.coe_natCast] using hlocal

end TauCeti.TwistedLattice
