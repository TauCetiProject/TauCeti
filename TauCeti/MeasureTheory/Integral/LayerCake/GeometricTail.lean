/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Integral.Lebesgue.Encard

/-!
# Truncated means under a geometric tail

Let `X` be a function with values in `ℕ` whose tail from `k` on is geometric,
`μ {t ≤ X} ≤ C r ^ t` for `t ≥ k`. Then the part of its mean carried by the set `{k ≤ X}` is of the
order of `k` times the bound for that set:

  `∫ X 1{k ≤ X} dμ ≤ C r ^ k (k + r / (1 - r))`.

## Main results

* `MeasureTheory.Measure.lintegral_ite_le_natCast_le_of_measure_le_mul_pow`: this bound, for any
  measure and any function with values in `ℕ`, measurable or not.
-/

public section

open TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

/-- **The truncated mean under a geometric tail.** If `μ {t ≤ X} ≤ C r ^ t` for every `t ≥ k`, then
the integral of `X` over `{k ≤ X}` is at most `C r ^ k (k + r / (1 - r))`. For `r ≥ 1` the quotient
is infinite. -/
theorem lintegral_ite_le_natCast_le_of_measure_le_mul_pow {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℕ) {k : ℕ} {C r : ℝ≥0∞}
    (h : ∀ t, k ≤ t → μ {ω | t ≤ X ω} ≤ C * r ^ t) :
    ∫⁻ ω, (if k ≤ X ω then (X ω : ℝ≥0∞) else 0) ∂μ ≤ C * r ^ k * (k + r * (1 - r)⁻¹) := by
  refine (lintegral_le_tsum_measure_natCast_lt μ _).trans ?_
  -- Below `k` every superlevel set is `{k ≤ X}`, and from `k` on they are the tails of `X`.
  rw [← CompleteLattice.summable.sum_add_tsum_nat_add' (k := k), mul_add]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∑ _i ∈ Finset.range k, C * r ^ k := by
          refine Finset.sum_le_sum fun i _ ↦ (measure_mono fun ω hω ↦ ?_).trans (h k le_rfl)
          by_contra hk
          rw [Set.mem_ofPred_eq] at hk
          simp [hk] at hω
      _ = _ := by simp [mul_comm]
  · calc _ ≤ ∑' i : ℕ, C * r ^ k * r ^ (i + 1) := by
          refine tsum_le_tsum fun i ↦ ?_
          rw [mul_assoc, ← pow_add]
          refine (measure_mono fun ω hω ↦ ?_).trans (h (k + (i + 1)) (Nat.le_add_right _ _))
          by_cases hk : k ≤ X ω
          · have : i + k < X ω := by
              simpa only [Set.mem_ofPred_eq, ite_eq_left hk, Nat.cast_lt] using hω
            simp only [Set.mem_ofPred_eq]
            omega
          · simp [hk] at hω
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]

end MeasureTheory.Measure
