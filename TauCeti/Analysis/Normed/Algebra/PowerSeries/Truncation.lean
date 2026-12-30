/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Truncation of a power series in a Banach algebra

If `∑ c k • x ^ k` sums to `s` in a complete normed algebra, with coefficients bounded by `C` from
degree `m + 2` on and `‖x‖ < 1`, then the tail after the terms of degree at most `m + 1` factors
as `x * r` with `‖r‖ ≤ C * ‖x‖ ^ (m + 1) * (1 - ‖x‖)⁻¹`. The case `m = 0` gives the linear
remainder of the logarithm series. The case `m = 1`, on `‖x‖ ≤ 1 / 2`, is the common estimate
behind the quadratic remainders of the exponential and logarithm series.

## Main results

* `HasSum.exists_eq_sum_range_add_mul`: `s = ∑ i < m + 2, c i • x ^ i + x * r` with
  `‖r‖ ≤ C * ‖x‖ ^ (m + 1) * (1 - ‖x‖)⁻¹` for `‖x‖ < 1`.
* `HasSum.exists_eq_sum_range_three_add_mul`: `s = ∑ i < 3, c i • x ^ i + x * r` with
  `‖r‖ ≤ 2 * C * ‖x‖ ^ 2` for `‖x‖ ≤ 1 / 2`.

## Provenance

The tail estimate is extracted from the proof of `New.DiscreteSeries.exists_exp_eq_add_mul` in
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh)
(commit `72fead1`, `src/New/Appendix/DiscreteSeries/MinorSecondOrder.lean`, Apache 2.0, Copyright
2026 Anthropic, PBC), generalized from the exponential series of complex matrices to any power
series in a complete normed algebra with bounded coefficients, and to any truncation order.
-/

public section

namespace HasSum

/-- If `∑ c k • x ^ k` sums to `s` in a complete normed algebra, `‖c (k + (m + 2))‖ ≤ C` for all
`k` and `‖x‖ < 1`, then `s` minus the truncation `∑ i < m + 2, c i • x ^ i` factors as `x * r` with
`‖r‖ ≤ C * ‖x‖ ^ (m + 1) * (1 - ‖x‖)⁻¹`. -/
theorem exists_eq_sum_range_add_mul {𝕂 A : Type*} [NormedField 𝕂] [NormedRing A]
    [NormedAlgebra 𝕂 A] [CompleteSpace A] {c : ℕ → 𝕂} {x s : A} {C : ℝ} (m : ℕ)
    (hs : HasSum (fun k ↦ c k • x ^ k) s) (hc : ∀ k, ‖c (k + (m + 2))‖ ≤ C) (hx : ‖x‖ < 1) :
    ∃ r : A, s = ∑ i ∈ Finset.range (m + 2), c i • x ^ i + x * r ∧
      ‖r‖ ≤ C * ‖x‖ ^ (m + 1) * (1 - ‖x‖)⁻¹ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  let term (k : ℕ) : A := c (k + (m + 2)) • x ^ (k + (m + 1))
  have h_geom := (hasSum_geometric_of_lt_one (norm_nonneg x) hx).mul_left (C * ‖x‖ ^ (m + 1))
  have h_term (k : ℕ) : ‖term k‖ ≤ C * ‖x‖ ^ (m + 1) * ‖x‖ ^ k := by
    rw [norm_smul, mul_assoc, ← pow_add, add_comm (m + 1) k]
    exact mul_le_mul (hc k) (norm_pow_le' x (by omega)) (norm_nonneg _) hC
  refine ⟨∑' k, term k, ?_, tsum_of_norm_bounded h_geom h_term⟩
  rw [← hasSum_nat_add_iff' (m + 2)] at hs
  refine eq_add_of_sub_eq' (hs.unique ?_)
  exact ((Summable.of_norm_bounded h_geom.summable h_term).hasSum.mul_left x).congr_fun fun k ↦ by
    simp only [term, mul_smul_comm, ← pow_succ', add_assoc, Nat.reduceAdd]

/-- If `∑ c k • x ^ k` sums to `s` in a complete normed algebra, `‖c (k + 3)‖ ≤ C` for all `k`
and `‖x‖ ≤ 1 / 2`, then `s` minus the quadratic truncation `∑ i < 3, c i • x ^ i` factors as
`x * r` with `‖r‖ ≤ 2 * C * ‖x‖ ^ 2`. -/
theorem exists_eq_sum_range_three_add_mul {𝕂 A : Type*} [NormedField 𝕂] [NormedRing A]
    [NormedAlgebra 𝕂 A] [CompleteSpace A] {c : ℕ → 𝕂} {x s : A} {C : ℝ}
    (hs : HasSum (fun k ↦ c k • x ^ k) s) (hc : ∀ k, ‖c (k + 3)‖ ≤ C) (hx : ‖x‖ ≤ 2⁻¹) :
    ∃ r : A, s = ∑ i ∈ Finset.range 3, c i • x ^ i + x * r ∧ ‖r‖ ≤ 2 * C * ‖x‖ ^ 2 := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  obtain ⟨r, h_eq, hr⟩ := hs.exists_eq_sum_range_add_mul 1 hc (by linarith)
  have hinv : (1 - ‖x‖)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
  refine ⟨r, h_eq, hr.trans ?_⟩
  calc C * ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ ≤ C * ‖x‖ ^ 2 * 2 := by gcongr
    _ = 2 * C * ‖x‖ ^ 2 := by ring

end HasSum
