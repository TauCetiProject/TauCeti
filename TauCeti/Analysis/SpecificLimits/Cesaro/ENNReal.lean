/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Cesàro means in `ℝ≥0∞`

The Cesàro means `(∑ k < n, u k) / n` of a sequence `u : ℕ → ℝ≥0∞` of finite terms converging
to `l` converge to `l`, also when `l = ∞`. As a corollary, an antitone sequence `c` with
`c 0 ≠ ∞` converges to `⨅ k, c k`, and so do its Cesàro means.

## Main results

* `ENNReal.tendsto_const_div_atTop_nhds_zero_nat`: `c / n → 0` for finite `c`.
* `ENNReal.tendsto_sum_range_div_of_tendsto`: Cesàro's theorem in `ℝ≥0∞`.
* `ENNReal.tendsto_sum_range_div_of_antitone`: the Cesàro means of an antitone sequence with
  finite first term tend to its infimum.
-/

public section

open Filter Finset Topology
open scoped ENNReal

namespace ENNReal

/-- For finite `c`, the sequence `c / n` tends to `0` in `ℝ≥0∞`. -/
theorem tendsto_const_div_atTop_nhds_zero_nat {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ ↦ c / n) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hc)

/-- **Cesàro's theorem in `ℝ≥0∞`.** If a sequence `u` of finite terms converges to `l`, possibly
`∞`, then so do its Cesàro means `(∑ k < n, u k) / n`. A single infinite term would make every
later mean infinite. -/
theorem tendsto_sum_range_div_of_tendsto {u : ℕ → ℝ≥0∞} {l : ℝ≥0∞} (hu : ∀ k, u k ≠ ∞)
    (h : Tendsto u atTop (𝓝 l)) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, u k) / n) atTop (𝓝 l) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · -- For `b < b' < u k` when `k ≥ m`, the mean is at least `b' - m * b' / n`.
    obtain ⟨b', hbb', hb'⟩ := exists_between hb
    obtain ⟨m, hm⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds hb'))
    have hbound : ∀ n, m ≤ n → 0 < n → b' - m * b' / n ≤ (∑ k ∈ range n, u k) / n :=
      fun n hmn hn ↦ by
        have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
        rw [tsub_le_iff_right, ← ENNReal.add_div,
          ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl (natCast_ne_top n)),
          ← sum_range_add_sum_Ico _ hmn]
        calc b' * n = ((n - m : ℕ) : ℝ≥0∞) * b' + m * b' := by
              rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hmn, mul_comm]
          _ = ∑ _k ∈ Ico m n, b' + m * b' := by simp
          _ ≤ ∑ k ∈ Ico m n, u k + m * b' := by
              gcongr with k hk
              exact (hm k (mem_Ico.mp hk).1).le
          _ ≤ ∑ k ∈ range m, u k + ∑ k ∈ Ico m n, u k + m * b' := by
              gcongr
              exact le_add_self
    have htend : Tendsto (fun n : ℕ ↦ b' - m * b' / n) atTop (𝓝 b') := by
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds
        (tendsto_const_div_atTop_nhds_zero_nat (mul_ne_top (natCast_ne_top m) hb'.ne_top))
        (Or.inl hb'.ne_top)
    filter_upwards [htend.eventually (lt_mem_nhds hbb'), eventually_ge_atTop (m + 1)] with n h1 h2
    exact h1.trans_le (hbound n (by omega) (by omega))
  · -- For `u k < b' < b` when `k ≥ m`, the mean is at most `(∑ k < m, u k) / n + b'`.
    obtain ⟨b', hlb', hb'b⟩ := exists_between hb
    obtain ⟨m, hm⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds hlb'))
    have hS : ∑ k ∈ range m, u k ≠ ∞ := ENNReal.sum_ne_top.2 fun k _ ↦ hu k
    have hbound : ∀ n, m ≤ n → 0 < n → (∑ k ∈ range n, u k) / n ≤ (∑ k ∈ range m, u k) / n + b' :=
      fun n hmn hn ↦ by
        have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
        rw [ENNReal.div_le_iff hn0 (natCast_ne_top n), add_mul,
          ENNReal.div_mul_cancel hn0 (natCast_ne_top n), ← sum_range_add_sum_Ico _ hmn]
        gcongr
        calc ∑ k ∈ Ico m n, u k ≤ ∑ _k ∈ Ico m n, b' :=
              sum_le_sum fun k hk ↦ (hm k (mem_Ico.mp hk).1).le
          _ = (n - m : ℕ) * b' := by simp
          _ ≤ b' * n := by rw [mul_comm]; gcongr; exact Nat.sub_le n m
    have htend : Tendsto (fun n : ℕ ↦ (∑ k ∈ range m, u k) / n + b') atTop (𝓝 b') := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat hS).add_const b'
    filter_upwards [htend.eventually (gt_mem_nhds hb'b), eventually_ge_atTop (m + 1)] with n h1 h2
    exact (hbound n (by omega) (by omega)).trans_lt h1

/-- The Cesàro means `(∑ k < n, c k) / n` of an antitone sequence `c` in `ℝ≥0∞` with `c 0 ≠ ∞`
tend to its infimum `⨅ k, c k`. -/
theorem tendsto_sum_range_div_of_antitone {c : ℕ → ℝ≥0∞} (hc : Antitone c) (h0 : c 0 ≠ ∞) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, c k) / n) atTop (𝓝 (⨅ k, c k)) :=
  tendsto_sum_range_div_of_tendsto (fun k ↦ ne_top_of_le_ne_top h0 (hc (Nat.zero_le k)))
    (tendsto_atTop_iInf hc)

end ENNReal
