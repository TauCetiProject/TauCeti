/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.Normed.Group.FiniteSum

/-!
# Partial sums against a growing scale

Two elementary estimates for sums weighted by a scale `d`.

* `TauCeti.tendsto_inv_smul_sum_range_of_summable_norm_div`: if `d` is monotone and tends to
  infinity and `∑ ‖z k‖ / d k` converges, then `(d n)⁻¹ • ∑ k < n, z k` tends to zero. This is
  the absolutely convergent case of Kronecker's lemma; it needs no summation by parts, since
  `‖z k‖ ≤ d n * (‖z k‖ / d k)` for `k ≤ n` once `d k > 0`.
* `TauCeti.sum_range_indicator_lt_le`: if from the index `N` on each weight `s (k + 1)` is at
  most `A` times the increment `c (k + 1) - c k` of a sequence of levels `c`, then the sum of
  the weights whose level lies below `t` is at most a constant plus `A * t`. This is a discrete
  form of `∫_{c < t} c' = t - c₀`.

These are the two deterministic steps in passing from a bound on the expected sizes of
discarded tails of truncated random variables to an almost sure bound on their normalized
partial sums, as in the truncation argument for the Hartman–Wintner law of the iterated
logarithm.

`Monotone.tendsto_sum_range_mul_log_div` transfers an asymptotic at scale `x / log x`
from full level cutoffs to prefixes of a sequence with bounded level multiplicities.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th ed. (2019), §2.5 (Kronecker's lemma).
-/

public section

open Filter Finset Topology

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a scale `d` is monotone and tends to infinity, and `∑ ‖z k‖ / d k` converges, then the
partial sums of `z` are negligible against `d`: `(d n)⁻¹ • ∑ k < n, z k → 0`. -/
theorem tendsto_inv_smul_sum_range_of_summable_norm_div {z : ℕ → E} {d : ℕ → ℝ}
    (hd : Monotone d) (hd_top : Tendsto d atTop atTop) (hz : Summable fun k ↦ ‖z k‖ / d k) :
    Tendsto (fun n ↦ (d n)⁻¹ • ∑ k ∈ range n, z k) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hdN, htail⟩ : ∃ N, 0 < d N ∧ ∑' k, ‖z (k + N)‖ / d (k + N) < ε / 2 :=
    ((hd_top.eventually_gt_atTop 0).and
      ((tendsto_sum_nat_add fun k ↦ ‖z k‖ / d k).eventually (gt_mem_nhds (half_pos hε)))).exists
  have hpos (k : ℕ) (hk : N ≤ k) : 0 < d k := hdN.trans_le (hd hk)
  have hhead : Tendsto (fun n ↦ (d n)⁻¹ • ∑ k ∈ range N, z k) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hd_top).smul_const (∑ k ∈ range N, z k)
  filter_upwards [Metric.tendsto_nhds.mp hhead (ε / 2) (half_pos hε), eventually_ge_atTop N]
    with n hn hNn
  rw [dist_zero_right] at hn ⊢
  rw [← sum_range_add_sum_Ico _ hNn, smul_add]
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hn ?_ |>.trans_eq (add_halves ε))
  have hsum : Summable fun k ↦ ‖z (k + N)‖ / d (k + N) := (summable_nat_add_iff N).mpr hz
  calc ‖(d n)⁻¹ • ∑ k ∈ Ico N n, z k‖
      ≤ ∑ k ∈ Ico N n, ‖z k‖ / d n := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos n hNn).le), mul_comm,
          ← div_eq_mul_inv, ← sum_div]
        exact div_le_div_of_nonneg_right (norm_sum_le _ _) (hpos n hNn).le
    _ ≤ ∑ k ∈ Ico N n, ‖z k‖ / d k := by
        refine sum_le_sum fun k hk ↦ ?_
        have hk := mem_Ico.mp hk
        exact div_le_div_of_nonneg_left (norm_nonneg _) (hpos k hk.1) (hd hk.2.le)
    _ = ∑ k ∈ range (n - N), ‖z (k + N)‖ / d (k + N) := by
        rw [sum_Ico_eq_sum_range]
        simp only [add_comm N]
    _ ≤ ∑' k, ‖z (k + N)‖ / d (k + N) :=
        hsum.sum_le_tsum _ fun k _ ↦ div_nonneg (norm_nonneg _) (hpos _ (Nat.le_add_left N k)).le
    _ ≤ ε / 2 := htail.le

/-- If from the index `N` on each weight `s (k + 1)` is at most `A` times the increment
`c (k + 1) - c k` of the levels `c`, with `A ≥ 0` and `c N ≥ 0`, then for `t ≥ 0` the weights
whose level lies below `t` sum to at most `∑ k ≤ N, |s k| + A * t`, whatever the number of
terms. -/
theorem sum_range_indicator_lt_le {s c : ℕ → ℝ} {A t : ℝ} {N : ℕ} (hA : 0 ≤ A)
    (hs : ∀ k ≥ N, s (k + 1) ≤ A * (c (k + 1) - c k)) (hc : 0 ≤ c N) (ht : 0 ≤ t) (n : ℕ) :
    ∑ k ∈ range n, {k | c k < t}.indicator s k ≤ ∑ k ∈ range (N + 1), |s k| + A * t := by
  set f : ℕ → ℝ := {k | c k < t}.indicator s
  have hf (k : ℕ) : f k ≤ |s k| := by
    simp only [f, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs
    · exact le_abs_self _
    · exact abs_nonneg _
  -- Past `N`, each term is bounded by an increment of `A * min (c k) t`.
  have hstep (k : ℕ) (hk : N ≤ k) : f (k + 1) ≤ A * min (c (k + 1)) t - A * min (c k) t := by
    rw [← mul_sub]
    by_cases hlt : c (k + 1) < t
    · simp only [f, Set.indicator_of_mem (s := {k | c k < t}) (Set.mem_ofPred.mpr hlt),
        min_eq_left hlt.le]
      exact (hs k hk).trans (mul_le_mul_of_nonneg_left (by linarith [min_le_left (c k) t]) hA)
    · simp only [f,
        Set.indicator_of_notMem (s := {k | c k < t}) (Set.notMem_ofPred_iff.mpr hlt),
        min_eq_right (not_lt.mp hlt)]
      exact mul_nonneg hA (sub_nonneg.mpr (min_le_right _ _))
  have hhead : ∑ k ∈ range (N + 1), f k ≤ ∑ k ∈ range (N + 1), |s k| :=
    sum_le_sum fun k _ ↦ hf k
  have htel (m : ℕ) : ∑ k ∈ range (N + 1 + m), f k ≤
      ∑ k ∈ range (N + 1), |s k| + (A * min (c (N + m)) t - A * min (c N) t) := by
    induction m with
    | zero => simpa using hhead
    | succ m ih =>
      rw [← add_assoc, sum_range_succ]
      have := hstep (N + m) (Nat.le_add_right N m)
      rw [show N + m + 1 = N + 1 + m by omega] at this
      rw [show N + (m + 1) = N + 1 + m by omega]
      linarith
  rcases le_or_gt n (N + 1) with hn | hn
  · calc ∑ k ∈ range n, f k ≤ ∑ k ∈ range n, |s k| := sum_le_sum fun k _ ↦ hf k
      _ ≤ ∑ k ∈ range (N + 1), |s k| :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn) fun k _ _ ↦ abs_nonneg _
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hA ht)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn.le
    refine (htel m).trans (add_le_add_right ?_ _)
    have h1 : A * min (c (N + m)) t ≤ A * t := mul_le_mul_of_nonneg_left (min_le_right _ _) hA
    have h2 : 0 ≤ A * min (c N) t := mul_nonneg hA (le_min hc ht)
    linarith

end TauCeti

/-- For bounded summands in norm order with bounded ties, the limiting constant in the
`x / log x` asymptotic is unchanged when passing from full norm cutoffs to prefixes. -/
theorem Monotone.tendsto_sum_range_mul_log_div {N : ℕ → ℕ} {B : ℕ}
    (hmono : Monotone N) (hB : ∀ i, N i < N (i + B))
    {f : ℕ → ℂ} {C : ℝ} (hf : ∀ i, ‖f i‖ ≤ C) {c : ℂ}
    (h : Tendsto (fun r : ℝ ↦ (∑ᶠ (i) (_ : (N i : ℝ) ≤ r), f i) * (Real.log r : ℂ) / r)
      atTop (𝓝 c)) :
    Tendsto (fun n ↦ (∑ i ∈ range n, f i) * (Real.log (N n) / (N n : ℂ))) atTop (𝓝 c) := by
  have hN : Tendsto N atTop atTop := by
    refine (tendsto_atTop_atTop_iff_of_monotone hmono).mpr fun b ↦ ?_
    induction b with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨i, hi⟩ := ih
      exact ⟨i + B, Nat.succ_le_of_lt (hi.trans_lt (hB i))⟩
  have hNr : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hlog : Tendsto (fun n ↦ (Real.log (N n) : ℂ) / (N n : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hNr)
  have hmono' : Monotone (fun n ↦ (N n : ℝ)) := Nat.mono_cast.comp hmono
  have herr := isBoundedUnder_le_mul_tendsto_zero
    (f := fun n ↦ (∑ᶠ (i) (_ : (N i : ℝ) ≤ N n), f i) - ∑ i ∈ range n, f i)
    (isBoundedUnder_of ⟨B * C, hmono'.norm_finsum_sub_sum_range_le
      (fun i ↦ Nat.cast_lt.mpr (hB i)) hf⟩) hlog
  simpa only [Function.comp_def, Complex.ofReal_natCast, sub_mul, mul_div_assoc,
    sub_sub_cancel, sub_zero] using (h.comp hNr).sub herr
