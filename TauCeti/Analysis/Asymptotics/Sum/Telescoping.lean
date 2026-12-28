/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Log.SumLogDiv.Sq
import TauCeti.Analysis.SpecialFunctions.Pow.ForwardDiff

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

The Stolz–Cesàro theorem also has a form for sequences tending to `0`: if `v → 0`, if the real
sequence `w` is eventually nonincreasing, and if the increments of `v` are `o` of those of `w`,
then `v = o(w)` (`Asymptotics.IsLittleO.of_succ_sub`). Comparison with `w n = n ^ (-p)` turns
the exact order of the decrements of a sequence `v → 0` into that of the sequence: if
`n ^ (p + 1) (v n - v (n + 1)) → C`, then `n ^ p v n → C / p`
(`Filter.Tendsto.rpow_mul_of_sub_succ`).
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

/-- **Stolz–Cesàro for sequences tending to `0`.** Let `v` be a sequence in a seminormed group
tending to `0`, and `w` an eventually nonincreasing real sequence. If
`v (n + 1) - v n = o(w (n + 1) - w n)`, then `v = o(w)`. The case of interest is `w → 0`; otherwise
`|w|` is eventually bounded below. -/
theorem _root_.Asymptotics.IsLittleO.of_succ_sub {E : Type*} [SeminormedAddCommGroup E]
    {v : ℕ → E} {w : ℕ → ℝ} (h : (fun n ↦ v (n + 1) - v n) =o[atTop] fun n ↦ w (n + 1) - w n)
    (hv : Tendsto v atTop (𝓝 0)) (hanti : ∀ᶠ n in atTop, w (n + 1) ≤ w n) : v =o[atTop] w := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hanti
  have hanti' : Antitone fun n ↦ w (n + N₀) := antitone_nat_of_succ_le fun n ↦ by
    simpa only [Nat.add_right_comm] using hN₀ (n + N₀) (Nat.le_add_left _ _)
  rcases tendsto_atTop_of_antitone hanti' with hbot | ⟨l, hl⟩
  · exact ((isLittleO_one_iff ℝ).2 hv).trans ((isLittleO_const_left_of_ne one_ne_zero).2
      (tendsto_abs_atBot_atTop.comp ((tendsto_add_atTop_iff_nat N₀).1 hbot)))
  replace hl := (tendsto_add_atTop_iff_nat N₀).1 hl
  rcases eq_or_ne l 0 with rfl | hl0
  swap
  · exact ((isLittleO_one_iff ℝ).2 hv).trans_isBigO ((isBigO_const_const 1 hl0 atTop).trans
      ((isEquivalent_const_iff_tendsto hl0).2 hl).symm.isBigO)
  refine .of_bound fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((h.bound hε).and hanti)
  have htel {n : ℕ} (hn : N ≤ n) {M : ℕ} (hM : n ≤ M) : ‖v n - v M‖ ≤ ε * (w n - w M) := by
    calc ‖v n - v M‖ ≤ ∑ i ∈ Ico n M, ε * -(w (i + 1) - w i) := by
          rw [← dist_eq_norm]
          refine dist_le_Ico_sum_of_dist_le hM fun {i} hi _ ↦ ?_
          obtain ⟨hstep, hle⟩ := hN i (hn.trans hi)
          rwa [Real.norm_of_nonpos (sub_nonpos.2 hle), ← dist_eq_norm, dist_comm] at hstep
      _ = ε * (w n - w M) := by
          rw [← mul_sum, sum_neg_distrib, sum_Ico_sub w hM, neg_sub]
  filter_upwards [eventually_ge_atTop N] with n hn
  have hlim : ‖v n‖ ≤ ε * w n := by
    simpa using le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hv).norm
      ((tendsto_const_nhds.sub hl).const_mul ε)
      (eventually_atTop.2 ⟨n, fun M hM ↦ htel hn hM⟩)
  exact hlim.trans (by gcongr; exact Real.le_norm_self _)

/-- If `n ^ (p + 1) (v n - v (n + 1)) → C` with `p ≠ 0`, then the increments of
`v n - (C / p) n ^ (-p)` are `o` of those of `n ^ (-p)`. -/
private theorem isLittleO_succ_sub_rpow_neg {v : ℕ → ℝ} {p C : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p + 1) * (v n - v (n + 1))) atTop (𝓝 C)) (hp : p ≠ 0) :
    (fun n : ℕ ↦ (v (n + 1) - C / p * ((n + 1 : ℕ) : ℝ) ^ (-p)) -
      (v n - C / p * (n : ℝ) ^ (-p))) =o[atTop]
        fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-p) - (n : ℝ) ^ (-p) := by
  have hw : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p + 1) * ((n : ℝ) ^ (-p) - ((n + 1 : ℕ) : ℝ) ^ (-p)))
      atTop (𝓝 p) := by
    simpa [Function.comp_def] using
      (Real.tendsto_rpow_add_one_mul_rpow_neg_sub p).comp tendsto_natCast_atTop_atTop
  have hdiff := (h.sub (hw.const_mul (C / p))).div hw hp
  rw [div_mul_cancel₀ _ hp, sub_self, zero_div] at hdiff
  refine isLittleO_of_tendsto' ?_ (hdiff.congr' ?_)
  · filter_upwards [hw.eventually_ne hp] with n hn h0
    exact absurd (by rw [← neg_sub, h0, neg_zero, mul_zero]) hn
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _).ne'
    simp only [Pi.div_apply]
    rw [mul_left_comm, ← mul_sub, mul_div_mul_left _ _ hn', ← neg_div_neg_eq]
    congr 1 <;> ring

/-- **The order of a sequence from that of its decrements.** If `v → 0` and
`n ^ (p + 1) (v n - v (n + 1)) → C`, then `n ^ p v n → C / p`. The case of interest is `p > 0`. For
`p < 0` the hypotheses force `C = 0`, and for `p = 0` the limit is `C / 0 = 0`. -/
theorem _root_.Filter.Tendsto.rpow_mul_of_sub_succ {v : ℕ → ℝ} {p C : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (p + 1) * (v n - v (n + 1))) atTop (𝓝 C))
    (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p * v n) atTop (𝓝 (C / p)) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simpa using hv
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  -- Compare `v n - (C / p) * n ^ (-p)` with `n ^ (-p)`, which is monotone in `n > 0`.
  have hlittle : (fun n : ℕ ↦ v n - C / p * (n : ℝ) ^ (-p)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-p) := by
    have hstep := isLittleO_succ_sub_rpow_neg h hp0
    rcases hp0.lt_or_gt with hp | hp
    · have hp' : 0 < -p := neg_pos.2 hp
      have hnorm (n : ℕ) : ‖(n : ℝ) ^ (-p)‖ = (n : ℝ) ^ (-p) :=
        Real.norm_of_nonneg (by positivity)
      have htop : Tendsto (fun n : ℕ ↦ ‖(n : ℝ) ^ (-p)‖) atTop atTop := by
        simpa only [hnorm, Function.comp_def] using (tendsto_rpow_atTop hp').comp hcast
      have hmono (n : ℕ) : (n : ℝ) ^ (-p) ≤ ((n + 1 : ℕ) : ℝ) ^ (-p) :=
        Real.rpow_le_rpow n.cast_nonneg (by simp) hp'.le
      -- The increments of `v n - (C / p) * n ^ (-p) + n ^ (-p)` are asymptotic to those of
      -- `n ^ (-p)`, so the sequences differ by `o (n ^ (-p))`.
      have hsum := isLittleO_sum_range_sub (M := 1) (G := fun n : ℕ ↦ (n : ℝ) ^ (-p))
        (S := fun n ↦ ((v (n + 1) - C / p * ((n + 1 : ℕ) : ℝ) ^ (-p)) -
          (v n - C / p * (n : ℝ) ^ (-p))) + (((n + 1 : ℕ) : ℝ) ^ (-p) - (n : ℝ) ^ (-p)))
        (by simpa only [add_sub_cancel_right] using hstep)
        (fun n ↦ by
          rw [one_mul, hnorm, hnorm, Real.norm_of_nonneg (sub_nonneg.2 (hmono n))]) htop
      refine (hsum.add (isLittleO_const_left.2 (.inr htop) :
        (fun _ ↦ v 0) =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ (-p))).congr_left fun n ↦ ?_
      rw [sum_add_distrib, sum_range_sub fun n : ℕ ↦ v n - C / p * (n : ℝ) ^ (-p),
        sum_range_sub fun n : ℕ ↦ (n : ℝ) ^ (-p), Nat.cast_zero, Real.zero_rpow hp'.ne']
      ring
    · exact IsLittleO.of_succ_sub (v := fun n : ℕ ↦ v n - C / p * (n : ℝ) ^ (-p))
        (w := fun n : ℕ ↦ (n : ℝ) ^ (-p)) hstep
        (by simpa only [mul_zero, sub_zero, Function.comp_apply] using
          hv.sub (((tendsto_rpow_neg_atTop hp).comp hcast).const_mul (C / p)))
        ((eventually_gt_atTop 0).mono fun n hn ↦
          Real.rpow_le_rpow_of_nonpos (by positivity) (by simp) (by simpa using hp.le))
  have hlim := hlittle.tendsto_div_nhds_zero.add_const (C / p)
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _).ne'
  rw [Real.rpow_neg n.cast_nonneg, sub_div, mul_div_cancel_right₀ _ (inv_ne_zero hn'),
    sub_add_cancel, div_inv_eq_mul, mul_comm]

open Real in
/-- Inverse-square tail with the logarithm of a scaled index, for any finite cutoff. -/
theorem sum_Ioc_log_mul_div_sq_le {N : ℝ} (hN : 1 ≤ N) {M : ℕ} (hM : 1 ≤ M) (u : ℕ) :
    ∑ i ∈ Ioc M u, log (N * i) / (i : ℝ) ^ 2 ≤ (1 + log (N * M)) / M := by
  have hN₀ := zero_lt_one.trans_le hN
  have hM₀ : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog := log_nonneg hN
  rcases le_or_gt M u with hu | hu
  · have hi : ∑ i ∈ Ioc M u, ((i : ℝ) ^ 2)⁻¹ ≤ (M : ℝ)⁻¹ :=
      (sum_Ioc_inv_sq_le_sub (Nat.ne_of_gt hM) hu).trans (sub_le_self _ (by positivity))
    calc
      _ = log N * (∑ i ∈ Ioc M u, ((i : ℝ) ^ 2)⁻¹) +
          ∑ i ∈ Ioc M u, log i / (i : ℝ) ^ 2 := by
        rw [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i hi ↦ ?_
        have hp : 0 < (i : ℝ) := Nat.cast_pos.mpr (lt_trans hM (mem_Ioc.mp hi).1)
        rw [log_mul hN₀.ne' hp.ne', add_div, div_eq_mul_inv (log N)]
      _ ≤ log N * (M : ℝ)⁻¹ + (1 + log M) / M :=
        add_le_add (mul_le_mul_of_nonneg_left hi hlog) (sum_Ioc_log_div_sq_le hM u)
      _ = _ := by rw [log_mul hN₀.ne' hM₀.ne']; ring
  · rw [Ioc_eq_empty_of_le hu.le, sum_empty]
    have h := log_nonneg (one_le_mul_of_one_le_of_one_le hN (Nat.one_le_cast.mpr hM))
    positivity

open Real in
/-- A real shift `T ≥ 2` in the denominator gives a bound uniform in the number of terms.
The term at zero costs at most half the target scale. For the rest we use the two
ordinary inverse-square tails starting just above `⌊T⌋₊`. -/
theorem sum_range_log_div_add_sq_le {T N : ℝ} (hT : 2 ≤ T) (hN : 1 ≤ N) (n : ℕ) :
    ∑ k ∈ range n, log (N * (k + 2 : ℝ)) / (T + k) ^ 2 ≤
      2 * ((1 + log (N * T)) / T) := by
  let M := ⌊T⌋₊
  have hM : 2 ≤ M := Nat.le_floor (by simpa using hT)
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hT₀ := two_pos.trans_le hT
  have hN₀ := zero_lt_one.trans_le hN
  have hmt : (M : ℝ) ≤ T := Nat.floor_le hT₀.le
  have ht : T < M + 1 := Nat.lt_floor_add_one T
  have ha := log_nonneg (one_le_mul_of_one_le_of_one_le hN (by linarith : 1 ≤ T))
  cases n with
  | zero => rw [sum_range_zero]; positivity
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, zero_add, add_zero]
    have h₀ : log (N * 2) / T ^ 2 ≤ (1 + log (N * T)) / T / 2 := by
      have hl := log_le_log (by positivity) (mul_le_mul_of_nonneg_left hT hN₀.le)
      field_simp
      nlinarith
    have h₁ : (1 + log (N * M)) / M ≤ 3 / 2 * ((1 + log (N * T)) / T) := by
      have hl := log_le_log (by positivity) (mul_le_mul_of_nonneg_left hmt hN₀.le)
      have hm : 0 < (M : ℝ) := by linarith
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hl hT₀.le,
        mul_le_mul_of_nonneg_right (show 2 * T ≤ 3 * M by linarith) (by linarith : 0 ≤ 1 +
          log (N * T))]
    have hs := (sum_Ioc_log_mul_div_sq_le hN (show 1 ≤ M by omega) (M + n)).trans h₁
    rw [show Ioc M (M + n) = Ico (M + 1) (M + n + 1) by ext; simp,
      sum_Ico_eq_sum_range, show M + n + 1 - (M + 1) = n by omega] at hs
    refine (add_le_add (le_trans (sum_le_sum ?_) hs) h₀).trans_eq (by ring)
    intro k _
    push_cast
    refine div_le_div₀ (log_nonneg (one_le_mul_of_one_le_of_one_le hN
      (by linarith))) (log_le_log (by positivity) ?_) (by positivity) ?_
    · exact mul_le_mul_of_nonneg_left (by linarith) hN₀.le
    · exact pow_le_pow_left₀ (by positivity) (by linarith) 2

end TauCeti
