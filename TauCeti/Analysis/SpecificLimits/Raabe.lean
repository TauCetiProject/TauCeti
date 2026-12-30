/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Raabe's test

The ratio test says nothing about a series whose ratios of consecutive terms tend to `1` in norm.
Raabe's test decides such series from the next order: the series converges absolutely if
`‖f (n + 1)‖ ≤ (1 - s / n) * ‖f n‖` for large `n`, for some `s > 1`. For scalar factors `1 + z n`
with `n * z n → c` the bound `‖1 + z n‖ ≤ 1 + r / n` holds for large `n` whenever `re c < r`, so
that only the real part of the first-order correction matters.

## Main results

* `TauCeti.summable_norm_of_mul_norm_succ_le`: Raabe's test, in a form without division.
* `TauCeti.eventually_norm_one_add_le_of_tendsto_natCast_mul`: the bound for the factors `1 + z n`.

Raabe's test, by a different proof, is also in
`DLMFMathlib/Analysis/SpecificLimits/RecurrenceRatios.lean`
(`summable_of_tendsto_natCast_mul_sub_one_norm_ratio`) in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Filter Topology

namespace TauCeti

/-- **Raabe's test**: if `n * ‖f (n + 1)‖ ≤ (n - s) * ‖f n‖` for all large `n`, with `s > 1`, then
`∑ ‖f n‖` converges. Terms of norm zero are allowed. -/
theorem summable_norm_of_mul_norm_succ_le {E : Type*} [SeminormedAddGroup E] {f : ℕ → E}
    {s : ℝ} (hs : 1 < s) (h : ∀ᶠ n : ℕ in atTop, n * ‖f (n + 1)‖ ≤ (n - s) * ‖f n‖) :
    Summable fun n ↦ ‖f n‖ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  -- The quantities `(n - 1) * ‖f n‖` decrease by at least `(s - 1) * ‖f n‖`.
  have hsum := (summable_and_tsum_le_sub_of_add_le (m := 0)
    (e := fun n ↦ ((n + (N + 1) : ℕ) - 1 : ℝ) * ‖f (n + (N + 1))‖)
    (a := fun n ↦ (s - 1) * ‖f (n + (N + 1))‖)
    (fun n ↦ mul_nonneg (sub_nonneg.2 hs.le) (norm_nonneg _)) (fun n ↦ ?_) fun n ↦ ?_).1
  · rw [summable_mul_left_iff (sub_pos.2 hs).ne'] at hsum
    exact (summable_nat_add_iff (N + 1)).1 hsum
  · have hn := hN (n + (N + 1)) (by lia)
    rw [show n + 1 + (N + 1) = n + (N + 1) + 1 by lia, Nat.cast_succ (n + (N + 1)),
      add_sub_cancel_right]
    linarith
  · refine mul_nonneg ?_ (norm_nonneg _)
    push_cast
    linarith [n.cast_nonneg (α := ℝ), N.cast_nonneg (α := ℝ)]

/-- If `n * z n` tends to `c` and `re c < r`, then `‖1 + z n‖ ≤ 1 + r / n` for all large `n`. -/
theorem eventually_norm_one_add_le_of_tendsto_natCast_mul {𝕜 : Type*} [RCLike 𝕜] {z : ℕ → 𝕜}
    {c : 𝕜} {r : ℝ} (hz : Tendsto (fun n : ℕ ↦ (n : 𝕜) * z n) atTop (𝓝 c))
    (hr : RCLike.re c < r) : ∀ᶠ n : ℕ in atTop, ‖1 + z n‖ ≤ 1 + r / n := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  -- After multiplication by `n` the squares differ by `2 * (r - re c)` in the limit.
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (r - RCLike.re ((n : 𝕜) * z n)) +
      (r ^ 2 - ‖(n : 𝕜) * z n‖ ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 (2 * (r - RCLike.re c))) := by
    simpa using (((RCLike.continuous_re.tendsto c).comp hz).const_sub r).const_mul 2 |>.add
      (((hz.norm.pow 2).const_sub (r ^ 2)).mul hinv)
  have hone : Tendsto (fun n : ℕ ↦ 1 + r * (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (hinv.const_mul r).const_add 1
  filter_upwards [hlim.eventually_const_lt (by linarith : 0 < 2 * (r - RCLike.re c)),
    hone.eventually_const_lt one_pos, eventually_gt_atTop 0] with n hn hpos hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  rw [div_eq_mul_inv]
  refine le_of_sq_le_sq ?_ hpos.le
  have hsq : ‖1 + z n‖ ^ 2 = 1 + 2 * RCLike.re (z n) + ‖z n‖ ^ 2 := by
    rw [← RCLike.normSq_eq_def', RCLike.normSq_add, ← RCLike.normSq_eq_def']
    simp
    ring
  have hre : RCLike.re ((n : 𝕜) * z n) = n * RCLike.re (z n) := by simp
  rw [hre, norm_mul, RCLike.norm_natCast] at hn
  have hmul := mul_pos hn (inv_pos.2 hn0')
  have heq : (2 * (r - n * RCLike.re (z n)) + (r ^ 2 - (n * ‖z n‖) ^ 2) * (n : ℝ)⁻¹) *
      (n : ℝ)⁻¹ = (1 + r * (n : ℝ)⁻¹) ^ 2 - (1 + 2 * RCLike.re (z n) + ‖z n‖ ^ 2) := by
    field_simp
    ring
  linarith

end TauCeti
