/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Asymptotics.Lemmas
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
(`TauCeti.inv_pow_succ_le_mul_inv_pow_sub_inv_pow`). Iterating this bounds solutions of a
perturbed recursion: if `r n → 0` and `r (n + 1) = r n + O(n^{-2}) ‖r n‖ + O(n^{-(k + 1)})`, then
`r n = O(n^{-k})` (`TauCeti.isBigO_inv_pow_of_tendsto_of_isBigO_succ_sub_sub`).

The Stolz–Cesàro theorem also has a form for sequences tending to `0`: if `v → 0`, if the real
sequence `w` is eventually nonincreasing, and if the increments of `v` are `o` of those of `w`,
then `v = o(w)` (`Asymptotics.IsLittleO.of_succ_sub`). Comparison with `w n = n ^ (-p)` turns
the exact order of the decrements of a sequence `v → 0` into that of the sequence: if
`n ^ (p + 1) (v n - v (n + 1)) → C`, then `n ^ p v n → C / p`
(`Filter.Tendsto.rpow_mul_of_sub_succ`).

The decrements may also be given in terms of the sequence itself, as for the iterates of a function
tangent to the identity at a fixed point. If `u → 0` is positive and
`(u n - u (n + 1)) / u n ^ (p + 1) → c` with `p > 0`, then the increments of `u n ^ (-p)` tend to
`p c`, so `u n ^ (-p) / n → p c` (`Filter.Tendsto.rpow_neg_div_natCast_of_sub_succ_div_rpow`), and
`n ^ (1 / p) u n → (p c) ^ (-1 / p)` when `c > 0`
(`Filter.Tendsto.rpow_inv_mul_of_sub_succ_div_rpow`).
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

/-- **A rate of convergence for a perturbed recursion.** Suppose `r n → 0` and
`r (n + 1) = r n + O(n^{-2}) ‖r n‖ + s n` with `s n = O(n^{-(k + 1)})`. Then `r n = O(n^{-k})`. -/
theorem isBigO_inv_pow_of_tendsto_of_isBigO_succ_sub_sub {E : Type*} [NormedAddCommGroup E]
    {r s : ℕ → E} (hr : Tendsto r atTop (𝓝 0)) {k : ℕ}
    (h : (fun n => r (n + 1) - r n - s n) =O[atTop] fun n => ((n : ℝ) ^ 2)⁻¹ * ‖r n‖)
    (hs : s =O[atTop] fun n => ((n : ℝ) ^ (k + 1))⁻¹) :
    r =O[atTop] fun n => ((n : ℝ) ^ k)⁻¹ := by
  -- Bootstrap: a bound `O(n^{-j})` for `j < k` improves to `O(n^{-(j + 1)})`.
  suffices ∀ j ≤ k, r =O[atTop] fun n => ((n : ℝ) ^ j)⁻¹ from this k le_rfl
  intro j hj
  induction j with
  | zero => simpa using hr.isBigO_one ℝ
  | succ j ih =>
    have h1 : (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹ * ‖r n‖) =O[atTop] fun n => ((n : ℝ) ^ (j + 1 + 1))⁻¹ :=
      ((isBigO_refl (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) atTop).mul (ih (by omega)).norm_left).congr_right
        fun n => by rw [← mul_inv, ← pow_add, add_comm 2 j]
    have h2 : (fun n : ℕ => ((n : ℝ) ^ (k + 1))⁻¹) =O[atTop]
        fun n => ((n : ℝ) ^ (j + 1 + 1))⁻¹ := by
      simpa only [Function.comp_def, inv_pow] using
        (isBigO_pow_pow_nhds_zero_of_le (𝕜 := ℝ) (by omega : j + 1 + 1 ≤ k + 1)).comp_tendsto
          tendsto_inv_atTop_nhds_zero_nat
    have hinc := ((h.trans h1).add (hs.trans h2)).congr_left fun n => sub_add_cancel _ (s n)
    simpa using isBigO_sub_of_tendsto_of_isBigO_succ_sub hr hinc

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

/-- **Power decay from decrements on the scale of the sequence.** If `u` is eventually positive,
`u → 0` and `(u n - u (n + 1)) / u n ^ (p + 1) → c` with `p > 0`, then `u n ^ (-p) / n → p c`. -/
theorem _root_.Filter.Tendsto.rpow_neg_div_natCast_of_sub_succ_div_rpow {u : ℕ → ℝ} {p c : ℝ}
    (h : Tendsto (fun n ↦ (u n - u (n + 1)) / u n ^ (p + 1)) atTop (𝓝 c)) (hp : 0 < p)
    (hu : Tendsto u atTop (𝓝 0)) (hpos : ∀ᶠ n in atTop, 0 < u n) :
    Tendsto (fun n : ℕ ↦ u n ^ (-p) / n) atTop (𝓝 (p * c)) := by
  -- With `x n = (u n - u (n + 1)) / u n → 0`, the increment of `u n ^ (-p)` is
  -- `u n ^ (-p) * ((1 - x n) ^ (-p) - 1)`, and `(1 - x) ^ (-p) - 1 = x * g x` with `g x → p`.
  set g : ℝ → ℝ := dslope (fun x ↦ (1 - x) ^ (-p)) 0 with hg
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (-p)) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_sub 1).rpow_const (p := -p) (by simp)
  have hg0 : Tendsto g (𝓝 0) (𝓝 p) := by
    have h0 := (continuousAt_dslope_same.2 hderiv.differentiableAt).tendsto
    rwa [dslope_same, hderiv.deriv] at h0
  have hx : Tendsto (fun n ↦ (u n - u (n + 1)) / u n) atTop (𝓝 0) := by
    have hup := hu.rpow_const (Or.inr hp.le)
    rw [Real.zero_rpow hp.ne'] at hup
    refine (by simpa using h.mul hup : Tendsto _ _ (𝓝 (0 : ℝ))).congr' ?_
    filter_upwards [hpos] with n hn
    rw [Real.rpow_add_one hn.ne']
    field_simp
  have hinc : Tendsto (fun n ↦ u (n + 1) ^ (-p) - u n ^ (-p)) atTop (𝓝 (p * c)) := by
    rw [mul_comm]
    refine (h.mul (hg0.comp hx)).congr' ?_
    filter_upwards [hpos, (tendsto_add_atTop_nat 1).eventually hpos] with n hn hn1
    have hdiff := sub_smul_dslope (fun x : ℝ ↦ (1 - x) ^ (-p)) 0 ((u n - u (n + 1)) / u n)
    have hratio : 1 - (u n - u (n + 1)) / u n = u (n + 1) / u n := by
      field_simp
      ring
    simp only [sub_zero, smul_eq_mul, Real.one_rpow, hratio, Real.div_rpow hn1.le hn.le,
      ← hg] at hdiff
    have hup : u n ^ (-p) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
    calc _ = u n ^ (-p) * ((u n - u (n + 1)) / u n * g ((u n - u (n + 1)) / u n)) := by
          rw [Function.comp_apply, Real.rpow_add_one hn.ne', Real.rpow_neg hn.le]
          field_simp
      _ = _ := by
          rw [hdiff]
          field_simp
  have hmean := hinc.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (u 0 ^ (-p)))
  rw [add_zero] at hmean
  refine hmean.congr fun n ↦ ?_
  rw [sum_range_sub fun k ↦ u k ^ (-p)]
  ring

/-- **Power decay from decrements on the scale of the sequence.** If `u` is eventually positive and
`(u n - u (n + 1)) / u n ^ (p + 1) → c` with `p > 0` and `c > 0`, then
`n ^ (1 / p) u n → (p c) ^ (-1 / p)`. In particular `u → 0`, which need not be assumed. -/
theorem _root_.Filter.Tendsto.rpow_inv_mul_of_sub_succ_div_rpow {u : ℕ → ℝ} {p c : ℝ}
    (h : Tendsto (fun n ↦ (u n - u (n + 1)) / u n ^ (p + 1)) atTop (𝓝 c)) (hp : 0 < p)
    (hc : 0 < c) (hpos : ∀ᶠ n in atTop, 0 < u n) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p⁻¹ * u n) atTop (𝓝 ((p * c) ^ (-p⁻¹))) := by
  have hu : Tendsto u atTop (𝓝 0) := by
    -- `u` is eventually decreasing and positive, and its limit cannot be positive.
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hpos.and (h.eventually (lt_mem_nhds hc)))
    have hanti : Antitone fun k ↦ u (k + N) := antitone_nat_of_succ_le fun k ↦ by
      obtain ⟨hk, hk'⟩ := hN (k + N) (Nat.le_add_left N k)
      have := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos hk _)).1 hk'
      rw [Nat.add_right_comm]
      linarith
    have hnonneg (k : ℕ) : 0 ≤ u (k + N) := (hN _ (Nat.le_add_left N k)).1.le
    have hl := (tendsto_add_atTop_iff_nat N).1
      (tendsto_atTop_ciInf hanti ⟨0, Set.forall_mem_range.2 hnonneg⟩)
    rcases (le_ciInf hnonneg).eq_or_lt with h0 | h0
    · rwa [← h0] at hl
    · have hquot := (hl.sub (hl.comp (tendsto_add_atTop_nat 1))).div
        (hl.rpow_const (p := p + 1) (Or.inl h0.ne')) (Real.rpow_pos_of_pos h0 _).ne'
      rw [sub_self, zero_div] at hquot
      exact absurd (tendsto_nhds_unique h hquot) hc.ne'
  refine ((h.rpow_neg_div_natCast_of_sub_succ_div_rpow hp hu hpos).rpow_const
    (p := -p⁻¹) (Or.inl (by positivity))).congr' ?_
  filter_upwards [hpos] with n hn
  have hroot : (u n ^ (-p)) ^ (-p⁻¹) = u n := by
    rw [← inv_neg, Real.rpow_rpow_inv hn.le (neg_ne_zero.2 hp.ne')]
  rw [Real.div_rpow (by positivity) n.cast_nonneg, hroot, Real.rpow_neg n.cast_nonneg]
  field_simp

end TauCeti
