/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.LatticeOverPairs.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.NormalizationBudget
import TauCeti.NumberTheory.Height.LatticeOverPairs.Seminorm
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.ShortForms

/-!
# Short spanning sets after prime-gain normalization

A short integral spanning family for the source of the projected Poincaré maps can be
used at every translate and every complex conjugate. In the twisted lattice on the target,
the rational normalizing factor cancels the local prime gains from the projected size
bound without requiring complex field automorphisms to preserve norms.

This is the spanning-set transfer in `New.Data.span_short_integralRamified_eq_top` in
`grh/src/New/Reduction/ShortAndEnough.lean` of lsernau/grh-lean at `72fead1`.
-/

public section

open Real

namespace TauCeti.OneSidedBound

/-- Suppose a set of integral source vectors spans the source, and its projected images
satisfy the squared-norm estimate with the prime gains included. After rescaling the maps
by the inverse gain factor, integral source vectors satisfying the gain-free estimate at
all translates and all conjugates still span. Here `H` is the main amount minus the
weighted remainder, and `θ(X) + log N` pays for rounding the prime exponents. -/
theorem span_short_of_inverse_gain_factor
    {T C U V ι : Type*} [One T] [Fintype C] [AddCommMonoid U] [Module ℂ U]
    [AddCommMonoid V] [Module ℂ V] {S : T → Type*}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)]
    (L : TwistedLattice S C V) (P : ι → U →ₗ[ℂ] V) {integral gen : Set U}
    (hspan : Submodule.span ℂ gen = ⊤) (hint : gen ⊆ integral)
    (d : ℕ) [Fact d.Prime] (N : Nat.Primes) {X m f x b : ℕ}
    (gain loss : Nat.Primes → ℝ) (H : ℝ)
    (hf : 0 < f) (hxb : x ^ 98 ≤ b) (hb : 64 ≤ log b)
    (hscale : log X ^ 6 ≤ log b) (hm : m ^ 2 ≤ 4 * x)
    (hN : log N.val ≤ 30 * m * log b) (hround : Chebyshev.theta X + log N.val ≤ b)
    (hloss : ∀ p ∈ insert N (smallNonsplitPrimes d X),
      loss p ≤ allowedLoss d X m N.val f (x * b) b p.val)
    (hproj : ∀ u ∈ gen, ∀ i σ,
      L.normSqAt σ (P i u) ≤ exp (H +
        2 * (∑ p ∈ insert N (smallNonsplitPrimes d X), gain p * log p.val) +
        2 * (f * (x * (b : ℝ)) * log b ^ 3) + (x : ℝ) ^ 99)) :
    Submodule.span ℂ {u ∈ integral | ∀ i σ,
      L.normSqAt σ (((insert N (smallNonsplitPrimes d X)).inverseGainFactor gain loss : ℂ) •
        P i u) ≤ exp (H + f * (x * (b : ℝ)) * log b ^ 4)} = ⊤ := by
  let primes := insert N (smallNonsplitPrimes d X)
  let c := primes.inverseGainFactor gain loss
  let G := ∑ p ∈ primes, gain p * log p.val
  have hm₀ : m ≠ 0 := by
    rintro rfl
    have hpos : 0 < log (N.val : ℝ) := log_pos (by exact_mod_cast N.property.one_lt)
    exact hpos.not_ge (by simpa only [Nat.cast_zero, mul_zero, zero_mul] using hN)
  have hx : 0 < x := by
    by_contra! h
    have hmpos : 0 < m ^ 2 := pow_pos (Nat.pos_of_ne_zero hm₀) _
    omega
  have hc₀ : (0 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (primes.inverseGainFactor_pos gain loss).le
  have hc' := log_inverseGainFactor_le_of_le_allowedLoss d N gain loss hb hscale hm hN hloss
  simp only [Nat.cast_mul] at hc'
  have hc : log ‖(c : ℝ)‖ ≤ -G + f * (x * (b : ℝ)) * log b ^ 3 + b := by
    rw [Real.norm_of_nonneg hc₀]
    exact hc'.trans (by linarith only [hround])
  apply top_unique
  rw [← hspan]
  apply Submodule.span_mono
  intro u hu
  refine ⟨hint hu, fun i σ ↦ ?_⟩
  -- Apply the scalar estimate to the real square root of the conjugated Gram norm.
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  have hnonneg := L.normSqAt_nonneg σ (P i u)
  have hr := norm_sq_smul_le_exp_of_prime_gain_bound (c : ℝ) (√(L.normSqAt σ (P i u)))
    (by exact_mod_cast hf) (by exact_mod_cast hx) (by exact_mod_cast hxb) (by linarith only [hb])
    hc (by simpa only [Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt hnonneg] using hproj u hu i σ)
  rw [L.normSqAt_rat_smul σ c]
  simpa only [smul_eq_mul, norm_mul, mul_pow, Real.norm_of_nonneg (sqrt_nonneg _),
    sq_sqrt hnonneg, Rat.norm_cast_real] using hr

end TauCeti.OneSidedBound
