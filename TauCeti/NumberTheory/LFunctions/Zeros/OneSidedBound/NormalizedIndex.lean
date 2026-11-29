/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.ColengthIndex
public import TauCeti.NumberTheory.Height.LatticeOverPairs.IntegralGram
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.PrimeAdicGain

/-!
# Index bounds after prime-gain normalization

A single local submodule of short colength can witness the divisibility of all allowed
lifts. Scaling by the rational inverse gain factor sends that submodule into the integral
vectors of the target twisted lattice. Thus a family of normalized images has a determinant
index bound that charges the colength once at each prime, regardless of the family size.

This is the local-to-global comparison in `New.Data.normalizedPoincare_mem_integralVectors`
and `New.Data.indexLe_normalizedPoincare` of [grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/ShortAndEnough.lean
-/

public section

open Matrix
open scoped ComplexOrder InnerProductSpace NNReal

namespace TauCeti

variable {T V : Type*} [One T] [AddCommMonoid V] [Module ℂ V]
variable {C F : T → Type*} [∀ t, Fintype (C t)]
variable [∀ t, NormedAddCommGroup (F t)] [∀ t, InnerProductSpace ℂ (F t)]
variable {lift : ∀ t, V →ₗ[ℂ] F t} {allowed : T → Nat.Primes → Prop}
variable {coord : ∀ t, F t →ₗ[ℂ] (C t → ℂ)} {G : ∀ t, Matrix (C t) (C t) ℚ}
variable {hpos : ((G 1).map (algebraMap ℚ ℂ)).PosDef}
variable {hinner : ∀ t (x y : F t),
  ⟪x, y⟫_ℂ = star (coord t x) ⬝ᵥ ((G t).map (algebraMap ℚ ℂ) *ᵥ coord t y)}
variable {hG : ∀ t (ι : PrimePadicIso), allowed t ι.primeIndex →
  ∀ i j, algebraMap ℚ ℂ (G t i j) ∈ ι.integers}

/-- If the coordinates of every allowed lift have local norm at most `p ^ (loss p - gain p)`,
scaling the vector by the inverse gain factor makes it integral in the coordinate lattice. -/
theorem PrimePadicIso.inverseGainFactor_smul_mem_integralVectors (ι : PrimePadicIso)
    (P : Finset Nat.Primes) (gain loss : Nat.Primes → ℝ) {v : V}
    (hout : ι.primeIndex ∉ P → loss ι.primeIndex ≤ gain ι.primeIndex)
    (hnorm : ∀ t, allowed t ι.primeIndex → ∀ i,
      ‖ι.iso (coord t (lift t v) i)‖ ≤ (ι.prime : ℝ) ^ (loss ι.primeIndex - gain ι.primeIndex)) :
    ((P.inverseGainFactor gain loss : ℚ) : ℂ) • v ∈
      (TwistedLattice.ofIntegralGram lift allowed coord G hpos hinner hG).integralVectors ι := by
  simp only [TwistedLattice.mem_integralVectors_iff, TwistedLattice.mem_integral_ofIntegralGram_iff,
    TwistedLattice.ofIntegralGram_allowed, TwistedLattice.ofIntegralGram_lift,
    LinearMap.map_smul, Pi.smul_apply, smul_eq_mul]
  intro t ht i
  have hp : ι.primeIndex = ⟨ι.prime, ι.fact_prime.out⟩ :=
    Subtype.ext ι.coe_primeIndex
  exact ι.inverseGainFactor_mul_mem_integers_of_norm_le P gain loss
    (by simpa only [← hp] using hout) (by simpa only [← hp] using hnorm t ht i)

/-- Suppose that at each prime-adic embedding `X` lies in a source submodule `M`, and the
divisibility submodule `N` has colength in `M` dividing `p ^ j`, with `j ≤ D * loss p`.
The same `N` must give the net gain for every allowed twist.
For any finite family of images of `X` under the normalized map, its index is at most `D * B`,
where `B` bounds the logarithmic subtotals of `loss`. For the normalized Poincaré maps, `D`
is the dimension of the full source, before restriction to its ramified part. -/
theorem OneSidedBound.indexLe_inverseGain_normalized_images
    {U I : Type*} [AddCommMonoid U] [Module ℂ U] [Fintype I] [DecidableEq I]
    (f : U →ₗ[ℂ] V) (X : Set U) {y : I → V} (P : Finset Nat.Primes)
    (gain : Nat.Primes → ℝ) (loss : Nat.Primes → ℝ≥0) (D : ℕ) {B : ℝ}
    (hout : ∀ p ∉ P, (loss p : ℝ) ≤ gain p)
    (hbudget : ∀ Q : Finset Nat.Primes, ∑ p ∈ Q, (loss p : ℝ) * Real.log (p : ℕ) ≤ B)
    (hlocal : ∀ ι : PrimePadicIso,
      ∃ M N : Submodule ι.integers U, X ⊆ M ∧ ∃ j : ℕ,
        (j : ℝ) ≤ D * (loss ι.primeIndex : ℝ) ∧
        M.ColengthDvd N ((ι.prime : ι.integers) ^ j) ∧
        ∀ u ∈ N, ∀ t, allowed t ι.primeIndex → ∀ i,
          ‖ι.iso (coord t (lift t (f u)) i)‖ ≤
            (ι.prime : ℝ) ^ ((loss ι.primeIndex : ℝ) - gain ι.primeIndex))
    (hy : ∀ i, y i ∈ (((P.inverseGainFactor gain (fun p ↦ loss p) : ℚ) : ℂ) • f) '' X) :
    PrimePadicIso.IndexLe
      (TwistedLattice.ofIntegralGram lift allowed coord G hpos hinner hG).integralVectors y
      (D * B) := by
  classical
  let e (n : ℕ) : ℝ≥0 := if hp : n.Prime then D * loss ⟨n, hp⟩ else 0
  refine PrimePadicIso.indexLe_of_colengthDvd e (fun Q hQ ↦ ?_) fun ι ↦ ?_
  · calc
      ∑ p ∈ Q, (e p : ℝ) * Real.log p =
          ∑ p ∈ Q.subtype Nat.Prime, (e (p : ℕ) : ℝ) * Real.log (p : ℕ) :=
        (Finset.sum_subtype_of_mem (f := fun p ↦ (e p : ℝ) * Real.log p) hQ).symm
      _ = D * ∑ p ∈ Q.subtype Nat.Prime, (loss p : ℝ) * Real.log (p : ℕ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [e, dite_eq_left p.property, NNReal.coe_mul, NNReal.coe_natCast, mul_assoc]
      _ ≤ D * B := mul_le_mul_of_nonneg_left (hbudget _) (Nat.cast_nonneg D)
  · obtain ⟨M, N, hXM, j, hj, hcol, hnorm⟩ := hlocal ι
    let L := TwistedLattice.ofIntegralGram lift allowed coord G hpos hinner hG
    let F := (((P.inverseGainFactor gain (fun p ↦ loss p) : ℚ) : ℂ) • f).restrictScalars ι.integers
    have hN : N.map F ≤ L.integralVectors ι := by
      rw [Submodule.map_le_iff_le_comap]
      intro u hu
      exact ι.inverseGainFactor_smul_mem_integralVectors P gain (fun p ↦ loss p) (hout _)
        (hnorm u hu)
    refine ⟨M.map F, fun i ↦ ?_, j, ?_, hcol.map F le_sup_left hN⟩
    · obtain ⟨u, hu, huy⟩ := hy i
      exact ⟨u, hXM hu, huy⟩
    · have hp : (⟨ι.prime, ι.fact_prime.out⟩ : Nat.Primes) = ι.primeIndex :=
        Subtype.ext ι.coe_primeIndex.symm
      simpa only [e, dite_eq_left ι.fact_prime.out, hp, NNReal.coe_mul, NNReal.coe_natCast] using hj

end TauCeti
