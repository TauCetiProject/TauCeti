/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The remainder of an alternating series

For an antitone sequence `f` whose alternating partial sums `∑ i ∈ range k, (-1) ^ i * f i` tend
to `l`, the partial sum with `k` terms differs from `l` by at most the first omitted term `f k`.
This combines the upper and lower bounds `Antitone.tendsto_le_alternating_series` and
`Antitone.alternating_series_le_tendsto` of Mathlib.

## Main statements

* `Antitone.abs_sum_range_neg_one_pow_mul_sub_le`: `|∑ i ∈ range k, (-1) ^ i * f i - l| ≤ f k`.
-/

public section

open Filter Finset

open scoped Topology

namespace Antitone

variable {E : Type*} [Ring E] [LinearOrder E] [IsOrderedRing E] [TopologicalSpace E]
  [OrderClosedTopology E] {l : E} {f : ℕ → E}

/-- **Alternating series remainder.** The partial sums of an alternating series of an antitone
sequence differ from the limit by at most the first omitted term. -/
theorem abs_sum_range_neg_one_pow_mul_sub_le
    (hfl : Tendsto (fun n ↦ ∑ i ∈ range n, (-1) ^ i * f i) atTop (𝓝 l)) (hfa : Antitone f)
    (k : ℕ) : |∑ i ∈ range k, (-1) ^ i * f i - l| ≤ f k := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · have h₁ := hfa.alternating_series_le_tendsto hfl m
    have h₂ := hfa.tendsto_le_alternating_series hfl m
    rw [sum_range_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h₂
    have hf : 0 ≤ f (2 * m) := (le_add_iff_nonneg_right _).1 (h₁.trans h₂)
    exact abs_sub_le_iff.2 ⟨(sub_nonpos.2 h₁).trans hf, sub_le_iff_le_add'.2 h₂⟩
  · have h₁ := hfa.tendsto_le_alternating_series hfl m
    have h₂ := hfa.alternating_series_le_tendsto hfl (m + 1)
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, pow_succ, pow_mul, neg_one_sq,
      one_pow, one_mul, neg_one_mul, ← sub_eq_add_neg] at h₂
    have hf : 0 ≤ f (2 * m + 1) := sub_le_self_iff _ |>.1 (h₂.trans h₁)
    exact abs_sub_le_iff.2 ⟨sub_le_comm.1 h₂, (sub_nonpos.2 h₁).trans hf⟩

end Antitone
