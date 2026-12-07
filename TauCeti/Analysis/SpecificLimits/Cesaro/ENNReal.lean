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
to `l` converge to `l`, also when `l = ∞`. An antitone sequence `c` with `c 0 ≠ ∞` converges to
`⨅ k, c k`, and so do its Cesàro means.

## Main results

* `ENNReal.tendsto_sum_range_div_of_tendsto`: Cesàro's theorem in `ℝ≥0∞`.
* `ENNReal.tendsto_sum_range_div_of_antitone`: the Cesàro means of an antitone sequence with
  finite first term tend to its infimum.
-/

public section

open Filter Finset Topology
open scoped ENNReal

namespace ENNReal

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
      have h0 : Tendsto (fun n : ℕ ↦ m * b' / n) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
          (Or.inr (mul_ne_top (natCast_ne_top m) hb'.ne_top))
      simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl hb'.ne_top)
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
      have h0 : Tendsto (fun n : ℕ ↦ (∑ k ∈ range m, u k) / n) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
          (Or.inr hS)
      simpa using h0.add_const b'
    filter_upwards [htend.eventually (gt_mem_nhds hb'b), eventually_ge_atTop (m + 1)] with n h1 h2
    exact (hbound n (by omega) (by omega)).trans_lt h1

/-- The Cesàro means `(∑ k < n, c k) / n` of an antitone sequence `c` in `ℝ≥0∞` with `c 0 ≠ ∞`
tend to its infimum `⨅ k, c k`. -/
theorem tendsto_sum_range_div_of_antitone {c : ℕ → ℝ≥0∞} (hc : Antitone c) (h0 : c 0 ≠ ∞) :
    Tendsto (fun n : ℕ ↦ (∑ k ∈ range n, c k) / n) atTop (𝓝 (⨅ k, c k)) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · -- Every term is at least the infimum, hence so is every mean of positive length.
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
    refine hb.trans_le ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl (natCast_ne_top n)), mul_comm]
    calc (n : ℝ≥0∞) * ⨅ k, c k = ∑ _k ∈ range n, ⨅ k, c k := by simp
      _ ≤ ∑ k ∈ range n, c k := sum_le_sum fun k _ ↦ iInf_le c k
  · -- For `c m < b`, split off the first `m` terms: the mean is at most `m * c 0 / n + c m`.
    obtain ⟨m, hm⟩ := iInf_lt_iff.1 hb
    have hbound : ∀ n, m ≤ n → 0 < n → (∑ k ∈ range n, c k) / n ≤ m * c 0 / n + c m :=
      fun n hmn hn ↦ by
        have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
        rw [ENNReal.div_le_iff hn0 (natCast_ne_top n), add_mul,
          ENNReal.div_mul_cancel hn0 (natCast_ne_top n), ← sum_range_add_sum_Ico _ hmn,
          mul_comm (c m)]
        gcongr
        · calc ∑ k ∈ range m, c k ≤ ∑ _k ∈ range m, c 0 :=
                sum_le_sum fun k _ ↦ hc (Nat.zero_le k)
            _ = m * c 0 := by simp
        · calc ∑ k ∈ Ico m n, c k ≤ ∑ _k ∈ Ico m n, c m :=
                sum_le_sum fun k hk ↦ hc (mem_Ico.mp hk).1
            _ = (n - m : ℕ) * c m := by simp
            _ ≤ n * c m := by gcongr; exact Nat.sub_le n m
    have htend : Tendsto (fun n : ℕ ↦ m * c 0 / n + c m) atTop (𝓝 (c m)) := by
      have h : Tendsto (fun n : ℕ ↦ m * c 0 / n) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
          (Or.inr (mul_ne_top (natCast_ne_top m) h0))
      simpa using h.add_const (c m)
    filter_upwards [htend.eventually (gt_mem_nhds hm), eventually_ge_atTop (m + 1)] with n h1 h2
    exact (hbound n (by omega) (by omega)).trans_lt h1

end ENNReal
