/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.PrimeSum
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Bounds

/-!
# Capped prime sums for admissible data

For `0 ≤ y ≤ x * b`, `AdmissibleData.placePrimeSum_mem_Icc` uses
`sum_prime_weight_mul_max_mem_Icc` to bound the whole prime sum at every place, with caps
given by `AdmissibleData.placeWeight`. The sum lies in `[0, 4 * y * log x₁]`;
`AdmissibleData.four_mul_log_x₁_le_log_b` compares the logarithmic cutoffs separately.

This follows `New.Data.primeSum_mem_Icc` in `grh/src/New/Reduction/PrimeSums.lean`
of [grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1)
(Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ}

/-- At any place `σ` of admissible data `D`, the capped prime sum at order
`0 ≤ y ≤ x * b` lies in `[0, 4 * y * log x₁]`. -/
theorem placePrimeSum_mem_Icc (D : AdmissibleData P vacuumBound x) {y : ℝ}
    (σ : (ZMod (P.q₁ (22 * D.e)))ˣ) (hy : y ∈ Set.Icc 0 (↑(x * D.b) : ℝ)) :
    P.placePrimeSum (22 * D.e) (x * D.b) (fun τ ↦ (D.placeWeight τ : ℝ)) y σ ∈
      Set.Icc 0 (4 * y * Real.log D.x₁) := by
  have hx₁ : (1 : ℝ) ≤ D.x₁ := by exact_mod_cast D.x₁_pos
  have hinterval : Finset.Icc 1 (x * D.b) = Finset.Ioc 0 (x * D.b) := by
    simpa only [zero_add] using Finset.Icc_add_one_left_eq_Ioc (a := 0) (b := x * D.b)
  rw [P.placePrimeSum_def, hinterval]
  exact sum_prime_weight_mul_max_mem_Icc hy.1 hx₁
    (fun n _ ↦ ⟨primeWeight_nonneg P.d 1 n, primeWeight_le_two_mul_vonMangoldt P.d 1 n⟩)
    (fun n _ ↦ hy.2.trans (by exact_mod_cast
      D.mul_b_le_x₁_mul_placeWeight (P.placeOfInt (22 * D.e) (-(n : ℤ)) * σ)))

end TauCeti.OneSidedBound.AdmissibleData
