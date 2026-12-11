/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale.Admissible
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Jet.Cost

/-!
# Jet costs on admissible theta-lift data

The auxiliary primes and host scale bound the logarithmic size of a jet. At each direction
order, the cutoff weights bound the prime-sum deduction, leaving at least the order times
`log b` even outside the sparse places.

These are the estimates of `New.Data.jetSize_mem_Icc` and `New.Data.jetSize_sub_primeSum_mem_Icc`
in [grh-lean, `New/Reduction/PrimeSums.lean`][prime-sums] (Apache 2.0,
Copyright 2026 Anthropic, PBC).

[prime-sums]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/PrimeSums.lean
-/

public section

open Real Set
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

/-- At every integral order `j ≤ b²`, the logarithmic jet size is between `20j log b`
and `25j log b`. -/
theorem jetSize_mem_Icc {j : ℕ} (hj : j ≤ D.b ^ 2) :
    jetSize (log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))) j ∈
      Icc (20 * j * log D.b) (25 * j * log D.b) := by
  obtain ⟨hl, hu⟩ := D.log_auxiliaryLevel_div_jetScale_mem_Icc
  exact OneSidedBound.jetSize_mem_Icc (by exact_mod_cast hj) hl hu

/-- At a place with direction order `κ`, the jet size after subtracting the capped prime sum
lies between `κ log b` and `25κ log b`. -/
theorem jetSize_sub_primeSum_mem_Icc (τ : (ZMod (P.q₁ (22 * D.e)))ˣ) :
    jetSize (log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField (22 * D.e)))) (D.cutoffWeight τ) -
      P.primeSum D (D.cutoffWeight τ) τ ∈
        Icc (D.cutoffWeight τ * log D.b) (25 * D.cutoffWeight τ * log D.b) := by
  obtain ⟨hl, hu⟩ := D.log_auxiliaryLevel_div_jetScale_mem_Icc
  rw [P.primeSum_def]
  refine P.jetSize_sub_placePrimeSum_mem_Icc τ (Nat.one_le_cast.mpr D.x₁_pos) ?_ ?_ ?_ hu
  · intro n _
    exact (D.cast_cutoffWeight_mem_Icc τ).2.trans (D.cast_mul_b_le_x₁_mul_cutoffWeight _)
  · exact_mod_cast (D.cutoffWeight_mem_Icc τ).2.trans (Nat.le_self_pow (by decide : 2 ≠ 0) D.b)
  · linarith only [hl, log_natCast_nonneg D.b, D.four_mul_log_x₁_le_log_b]

end TauCeti.OneSidedBound.AdmissibleData
