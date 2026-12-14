/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Partial sums asymptotic to a telescoping model

Let `G` be a sequence in a normed group whose norm tends to infinity, and suppose that `G` moves
outward at a bounded angle: `‖G (k + 1) - G k‖ ≤ M (‖G (k + 1)‖ - ‖G k‖)` for every `k`. If the
terms `S k` of a second sequence are asymptotic to the forward differences `G (k + 1) - G k`, then
the partial sums `∑_{k < n} S k` are `G n + o(G n)`.

This is a discrete Stolz–Cesàro theorem for vector-valued sequences. In the real case, a
sequence `G` of constant sign whose absolute value `|G|` is monotone satisfies the angle condition
with `M = 1`. In the complex case it allows models such as `G k = e^{c √k}` with `Re c > 0`, whose
differences rotate, so that the partial sums do not grow like the sums of the norms of their
terms.

Telescoping also turns a bound on the increments of a convergent sequence into a rate of
convergence: if `v n → L` and `v (m + 1) - v m = O(m^{-(k + 1)})`, then `v n - L = O(n^{-k})`
(`TauCeti.isBigO_sub_of_tendsto_of_isBigO_succ_sub`), since the terms `m^{-(k + 1)}` are dominated
by those of the telescoping series `∑ (m^{-k} - (m + 1)^{-k})`
(`TauCeti.inv_pow_succ_le_mul_inv_pow_sub_inv_pow`).
-/

public section

open Asymptotics Filter Finset
open scoped Topology

namespace TauCeti

/-- **Discrete Stolz–Cesàro for a model moving outward at a bounded angle.** Suppose
`‖G n‖ → ∞` and `‖G (k + 1) - G k‖ ≤ M (‖G (k + 1)‖ - ‖G k‖)` for every `k`. If
`S k - (G (k + 1) - G k) = o(G (k + 1) - G k)`, then `∑_{k < n} S k - G n = o(G n)`. -/
theorem isLittleO_sum_range_sub {E : Type*} [NormedAddCommGroup E] {S G : ℕ → E} {M : ℝ}
    (hS : (fun k => S k - (G (k + 1) - G k)) =o[atTop] fun k => G (k + 1) - G k)
    (hG : ∀ k, ‖G (k + 1) - G k‖ ≤ M * (‖G (k + 1)‖ - ‖G k‖))
    (hGtop : Tendsto (fun k => ‖G k‖) atTop atTop) :
    (fun n => ∑ k ∈ range n, S k - G n) =o[atTop] G := by
  have hsum_le (n : ℕ) : ∑ k ∈ range n, ‖G (k + 1) - G k‖ ≤ M * (‖G n‖ - ‖G 0‖) := by
    calc ∑ k ∈ range n, ‖G (k + 1) - G k‖ ≤ ∑ k ∈ range n, M * (‖G (k + 1)‖ - ‖G k‖) :=
          sum_le_sum fun k _ => hG k
      _ = M * (‖G n‖ - ‖G 0‖) := by rw [← mul_sum, sum_range_sub fun k => ‖G k‖]
  have hnorm_le (n : ℕ) : ‖G n‖ - ‖G 0‖ ≤ ∑ k ∈ range n, ‖G (k + 1) - G k‖ := by
    have h := norm_sum_le (range n) fun k => G (k + 1) - G k
    rw [sum_range_sub] at h
    linarith [norm_sub_norm_le (G n) (G 0)]
  have hsum_top : Tendsto (fun n => ∑ k ∈ range n, ‖G (k + 1) - G k‖) atTop atTop :=
    tendsto_atTop_mono hnorm_le (tendsto_atTop_add_const_right _ (-‖G 0‖) hGtop)
  -- The errors sum to `o` of the total variation of `G`, which is `O(‖G n‖)`.
  have herr := hS.norm_right.sum_range (fun k => norm_nonneg _) hsum_top
  have hvar : (fun n => ∑ k ∈ range n, ‖G (k + 1) - G k‖) =O[atTop] G := by
    refine IsBigO.of_bound |M| ?_
    filter_upwards [hGtop.eventually_ge_atTop ‖G 0‖] with n hn
    rw [Real.norm_of_nonneg (sum_nonneg fun k _ => norm_nonneg _)]
    calc ∑ k ∈ range n, ‖G (k + 1) - G k‖ ≤ M * (‖G n‖ - ‖G 0‖) := hsum_le n
      _ ≤ |M| * (‖G n‖ - ‖G 0‖) := mul_le_mul_of_nonneg_right (le_abs_self M) (by linarith)
      _ ≤ |M| * ‖G n‖ := by gcongr; linarith [norm_nonneg (G 0)]
  have hconst : (fun _ : ℕ => G 0) =o[atTop] G := isLittleO_const_left.2 (Or.inr hGtop)
  refine ((herr.trans_isBigO hvar).sub hconst).congr' (Eventually.of_forall fun n => ?_)
    EventuallyEq.rfl
  simp only [sum_sub_distrib (f := S), sum_range_sub]
  abel

/-- For `x ≥ 1` and `k ≥ 1`, `x^{-(k + 1)} ≤ 2^k / k (x^{-k} - (x + 1)^{-k})`: the terms of the
series `∑ m^{-(k + 1)}` are dominated by those of a telescoping series. -/
theorem inv_pow_succ_le_mul_inv_pow_sub_inv_pow {k : ℕ} (hk : 0 < k) {x : ℝ} (hx : 1 ≤ x) :
    (x ^ (k + 1))⁻¹ ≤ 2 ^ k / k * ((x ^ k)⁻¹ - ((x + 1) ^ k)⁻¹) := by
  have hx0 : 0 < x := one_pos.trans_le hx
  have ha : 0 < x ^ k := by positivity
  have hb : 0 < (x + 1) ^ k := by positivity
  -- Bernoulli's inequality gives `(x + 1)^k - x^k ≥ k x^k / x`; also `(x + 1)^k ≤ 2^k x^k`.
  have hbern : x ^ k * (1 + k * x⁻¹) ≤ (x + 1) ^ k := by
    have := one_add_mul_le_pow (by linarith [inv_pos.2 hx0] : (-2 : ℝ) ≤ x⁻¹) k
    calc x ^ k * (1 + k * x⁻¹) ≤ x ^ k * (1 + x⁻¹) ^ k := by gcongr
      _ = (x + 1) ^ k := by rw [← mul_pow, mul_add, mul_one, mul_inv_cancel₀ hx0.ne']
  have hupper : (x + 1) ^ k ≤ 2 ^ k * x ^ k := by
    rw [← mul_pow]; gcongr; linarith
  have hsub : k * (x ^ k * x⁻¹) ≤ (x + 1) ^ k - x ^ k := by nlinarith
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [inv_sub_inv ha.ne' hb.ne', pow_succ]
  calc (x ^ k * x)⁻¹ = 2 ^ k / k * (k * (x ^ k * x⁻¹) / (x ^ k * (2 ^ k * x ^ k))) := by
        field_simp
    _ ≤ 2 ^ k / k * (((x + 1) ^ k - x ^ k) / (x ^ k * (x + 1) ^ k)) := by
        gcongr
        exact (by positivity : (0 : ℝ) ≤ k * (x ^ k * x⁻¹)).trans hsub

/-- **A rate of convergence from the increments.** If `v n → L` and the increments
`v (m + 1) - v m` are `O(m^{-(k + 1)})`, then `v n - L = O(n^{-k})`. -/
theorem isBigO_sub_of_tendsto_of_isBigO_succ_sub {E : Type*} [NormedAddCommGroup E]
    {v : ℕ → E} {L : E} (hv : Tendsto v atTop (𝓝 L)) {k : ℕ}
    (h : (fun m => v (m + 1) - v m) =O[atTop] fun m => ((m : ℝ) ^ (k + 1))⁻¹) :
    (fun n => v n - L) =O[atTop] fun n => ((n : ℝ) ^ k)⁻¹ := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simpa using (hv.sub_const L).isBigO_one ℝ
  obtain ⟨K, hK, hKv⟩ := h.exists_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hKv.bound
  set C := 2 ^ k / k * K
  -- Telescoping: `‖v n - v M‖ ≤ C (n^{-k} - M^{-k})`.
  have htel {n : ℕ} (hn : max N 1 ≤ n) {M : ℕ} (hM : n ≤ M) :
      ‖v n - v M‖ ≤ C * (((n : ℝ) ^ k)⁻¹ - ((M : ℝ) ^ k)⁻¹) := by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hnM ih =>
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_max_right N 1).trans (hn.trans hnM)
      have hstep := hN M ((le_max_left N 1).trans (hn.trans hnM))
      rw [Real.norm_of_nonneg (by positivity)] at hstep
      calc ‖v n - v (M + 1)‖ ≤ ‖v n - v M‖ + ‖v (M + 1) - v M‖ := by
            simpa [norm_sub_rev (v (M + 1))] using norm_sub_le_norm_sub_add_norm_sub
              (v n) (v M) (v (M + 1))
        _ ≤ C * (((n : ℝ) ^ k)⁻¹ - ((M : ℝ) ^ k)⁻¹) + K * ((M : ℝ) ^ (k + 1))⁻¹ :=
            add_le_add ih hstep
        _ ≤ C * (((n : ℝ) ^ k)⁻¹ - (((M + 1 : ℕ) : ℝ) ^ k)⁻¹) := by
            push_cast
            have := inv_pow_succ_le_mul_inv_pow_sub_inv_pow hk hM1
            nlinarith [mul_le_mul_of_nonneg_left this hK.le]
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (Nat.one_pos.trans_le ((le_max_right N 1).trans hn))
  rw [Real.norm_of_nonneg (by positivity)]
  refine le_of_tendsto (tendsto_const_nhds.sub hv).norm (eventually_atTop.2 ⟨n, fun M hM => ?_⟩)
  exact (htel hn hM).trans (by gcongr; simp)

end TauCeti
