/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ValueDistribution.LogCounting.Basic
public import TauCeti.Analysis.Meromorphic.Counting.Basic

/-!
# Closed-ball zero counts and logarithmic counting increments

`TauCeti.zeroCount_mul_log_le_logCounting_sub` applies
`Function.locallyFinsuppWithin.sum_mul_log_le_logCounting_sub` to the positive part of
the meromorphic divisor, relating `TauCeti.zeroCount` to `ValueDistribution.logCounting`.

See Calegari, Dimitrov, and Tang, *The unbounded denominators conjecture*, §6.1.1.
-/

public section

open Function MeromorphicOn Set

namespace TauCeti

/-- The zero count in `Metric.closedBall 0 r`, weighted by `Real.log (R / r)`, is bounded by
the increment of `ValueDistribution.logCounting f 0` between radii `0 < r ≤ R`.
Both counts use the same totalized divisor, so no meromorphicity hypothesis is needed. -/
theorem zeroCount_mul_log_le_logCounting_sub (f : ℂ → ℂ) {r R : ℝ} (hr : 0 < r)
    (hrR : r ≤ R) :
    (zeroCount f Set.univ (Metric.closedBall 0 r) : ℝ) * Real.log (R / r) ≤
      ValueDistribution.logCounting f 0 R - ValueDistribution.logCounting f 0 r := by
  classical
  have hfin : (Metric.closedBall (0 : ℂ) r ∩
      support (fun z ↦ (divisor f univ z).toNat)).Finite :=
    zeroCount_support_finite <|
      divisor_finite_inter_support_of_isCompact
        (isCompact_closedBall 0 r) (subset_univ _) subset_rfl
  have hs : ∀ z ∈ hfin.toFinset, ‖z‖ ≤ r := by
    intro z hz
    exact mem_closedBall_zero_iff.mp (hfin.mem_toFinset.mp hz).1
  have hsum : (zeroCount f univ (Metric.closedBall 0 r) : ℝ) =
      ∑ z ∈ hfin.toFinset, ((divisor f univ)⁺ z : ℝ) := by
    rw [zeroCount_def, finsum_mem_eq_sum _ hfin, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [locallyFinsuppWithin.posPart_apply, posPart_def, ← Int.toNat_eq_max, Int.cast_natCast]
  rw [hsum, ValueDistribution.logCounting_zero]
  exact locallyFinsuppWithin.sum_mul_log_le_logCounting_sub
    (fun z _ ↦ by simp only [locallyFinsuppWithin.posPart_apply, posPart_nonneg]) hr hrR _ hs

end TauCeti
