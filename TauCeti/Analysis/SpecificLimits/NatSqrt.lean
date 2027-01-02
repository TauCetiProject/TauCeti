/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Topology.Algebra.InfiniteSum.Sigma

/-!
# Series in the integer square root

The integer square root `⌊√n⌋` takes the value `k` at the `2 k + 1` integers `n` with
`k ^ 2 ≤ n < (k + 1) ^ 2`. Grouping a series in `⌊√n⌋` by its value therefore gives a series with
the weights `2 k + 1`.

## Main results

* `HasSum.two_mul_add_one_nsmul_of_comp_natSqrt`: if `∑ f ⌊√n⌋` converges to `a`, then so does
  `∑ (2 k + 1) f k`.
* `ENNReal.tsum_pow_natSqrt`: `∑ r ^ ⌊√n⌋ = (1 + r) / (1 - r) ^ 2` for every `r` in `[0, ∞]`.
-/

public section

open scoped ENNReal NNReal

/-- **Grouping by the integer square root.** If the terms `f ⌊√n⌋` sum to `a`, then so do the
multiples `(2 k + 1) • f k`, since `⌊√n⌋ = k` for `2 k + 1` values of `n`. -/
theorem HasSum.two_mul_add_one_nsmul_of_comp_natSqrt {M : Type*} [AddCommMonoid M]
    [TopologicalSpace M] {f : ℕ → M} {a : M} (h : HasSum (fun n : ℕ ↦ f n.sqrt) a) :
    HasSum (fun k ↦ (2 * k + 1) • f k) a := by
  have hfib (k : ℕ) : Nat.sqrt ⁻¹' {k} = Finset.Ico (k * k) ((k + 1) * (k + 1)) := by
    ext n
    simpa [eq_comm] using Nat.eq_sqrt (a := k) (n := n)
  refine (h.nsmul_natCard_fiber fun k ↦ hfib k ▸ Finset.finite_toSet _).congr_fun fun k ↦ ?_
  rw [hfib, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_Ico]
  congr 1
  grind

/-- The series `∑ r ^ ⌊√n⌋` in `[0, ∞]` has the sum `(1 + r) / (1 - r) ^ 2`, which is infinite for
`r ≥ 1`. -/
theorem ENNReal.tsum_pow_natSqrt (r : ℝ≥0∞) :
    ∑' n : ℕ, r ^ n.sqrt = (1 + r) / (1 - r) ^ 2 := by
  obtain hr | hr := le_or_gt 1 r
  · rw [tsub_eq_zero_of_le hr, zero_pow two_ne_zero, ENNReal.div_zero (by simp)]
    exact top_unique <| (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm.trans_le
      (tsum_le_tsum fun n ↦ one_le_pow₀ hr)
  · lift r to ℝ≥0 using hr.ne_top
    have hr' : r < 1 := by exact_mod_cast hr
    have h : HasSum (fun k : ℕ ↦ (2 * k + 1) • r ^ k) ((1 + r) / (1 - r) ^ 2) := by
      rw [← NNReal.hasSum_coe]
      have := TauCeti.hasSum_affine_mul_geometric_of_norm_lt_one (x := (r : ℝ)) (by simpa) 2 1
      convert this using 1
      · simp
      · rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_sub hr'.le]
        push_cast
        ring
    have h' := HasSum.two_mul_add_one_nsmul_of_comp_natSqrt (f := fun k ↦ (r : ℝ≥0∞) ^ k)
      CompleteLattice.summable.hasSum
    rw [h'.unique (by simpa using ENNReal.hasSum_coe.2 h),
      ENNReal.coe_div (pow_ne_zero 2 (tsub_pos_of_lt hr').ne')]
    simp
