/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Topology.Instances.ENNReal

/-!
# Specific limits of sequences in `ℝ≥0∞`

## Main results

* `ENNReal.tendsto_natCast_div_add_atTop`: `n / (n + c) → 1` for finite `c`, the counterpart in
  `ℝ≥0∞` of Mathlib's `tendsto_natCast_div_add_atTop`, which is about division semirings.
* `ENNReal.exists_eventually_one_sub_le_div_of_tendsto_pow`: if `p nⁿ` has a nonzero limit, then
  `1 - p n = O(1 / n)`.
-/

public section

open Filter
open scoped ENNReal NNReal Topology

namespace ENNReal

/-- For finite `c`, the sequence `n / (n + c)` tends to `1` in `ℝ≥0∞`. For `c = ∞` it is `0`. -/
theorem tendsto_natCast_div_add_atTop {c : ℝ≥0∞} (hc : c ≠ ∞) :
    Tendsto (fun n : ℕ ↦ (n : ℝ≥0∞) / (n + c)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ 1 + c / n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat hc)
  have hinv := tendsto_inv_iff.2 h
  rw [inv_one] at hinv
  refine hinv.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [← ENNReal.div_self hn0 (natCast_ne_top n), ← ENNReal.add_div,
    ENNReal.inv_div (.inl (natCast_ne_top n)) (.inl hn0)]

/-- If the powers `p nⁿ` have a nonzero limit, then `1 - p n = O(1 / n)`. The subtraction is
truncated, so the terms with `p n > 1` satisfy the bound trivially. -/
theorem exists_eventually_one_sub_le_div_of_tendsto_pow {p : ℕ → ℝ≥0∞} {L : ℝ≥0∞}
    (h : Tendsto (fun n ↦ p n ^ n) atTop (𝓝 L)) (hL : L ≠ 0) :
    ∃ K : ℝ≥0, ∀ᶠ n : ℕ in atTop, 1 - p n ≤ K / n := by
  obtain ⟨ε, hε0, hεL⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hL)
  have hε : 0 < (ε : ℝ) := by exact_mod_cast hε0
  refine ⟨(-Real.log ε).toNNReal, ?_⟩
  filter_upwards [h.eventually (lt_mem_nhds hεL), eventually_gt_atTop 0] with n hn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rcases le_total 1 (p n) with hp | hp
  · simp [tsub_eq_zero_of_le hp]
  lift p n to ℝ≥0 using ne_top_of_le_ne_top ENNReal.one_ne_top hp with q
  -- `ε < qⁿ ≤ exp (-n (1 - q))`
  have hq : (ε : ℝ) < q ^ n := by exact_mod_cast hn
  have hexp : (q : ℝ) ^ n ≤ Real.exp (-(n * (1 - q))) := by
    calc (q : ℝ) ^ n ≤ Real.exp (-(1 - q)) ^ n := by
          gcongr
          linarith [Real.one_sub_le_exp_neg (1 - (q : ℝ))]
      _ = Real.exp (-(n * (1 - q))) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hlog : (n : ℝ) * (1 - q) ≤ -Real.log ε := by
    have := (Real.log_lt_iff_lt_exp hε).2 (hq.trans_le hexp)
    linarith
  rw [← ENNReal.ofReal_coe_nnreal (p := q), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ q.coe_nonneg, ← ENNReal.ofReal_natCast n,
    ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_div_of_pos hn0']
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hn0').2 hlog)

end ENNReal
