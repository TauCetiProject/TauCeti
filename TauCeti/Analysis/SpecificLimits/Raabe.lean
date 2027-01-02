/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.RCLike.NormSMul
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# Raabe's test

The ratio test says nothing about a series whose ratios of consecutive terms tend to `1` in norm.
Raabe's test can establish absolute convergence from the next-order correction. It suffices that
`‖f (n + 1)‖ ≤ (1 - s / n) * ‖f n‖` for large `n`, for some `s > 1`. For scalar factors `1 + z n`
with `n * z n → c` the bound `‖1 + z n‖ ≤ 1 + r / n` holds for large `n` whenever `re c < r`, so
that only the real part of the first-order correction matters.

## Main results

* `TauCeti.summable_norm_of_mul_norm_succ_le`: Raabe's test, in a form without division.
* `TauCeti.summable_add_of_coupled_le`: a version for two coupled nonnegative sequences.
* `Filter.Tendsto.eventually_norm_one_add_le_of_natCast_mul`: the bound for the factors `1 + z n`.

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

/-- Two nonnegative sequences, the first of which is multiplied in one step by at most
`1 - s / n` with `s > 1` and the second by at most a constant `q < 1`, up to mutual errors of
order `1 / n`, have a summable sum. -/
theorem summable_add_of_coupled_le {u v : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
    {s q M : ℝ} (hs : 1 < s) (hq : q < 1)
    (h₁ : ∀ᶠ n : ℕ in atTop, u (n + 1) ≤ (1 - s / n) * u n + M / n * v n)
    (h₂ : ∀ᶠ n : ℕ in atTop, v (n + 1) ≤ M / n * u n + (q + M / n) * v n) :
    Summable fun n ↦ u n + v n := by
  obtain ⟨t, ht, hts⟩ := exists_between hs
  -- The constant `M` may be increased to a positive one.
  wlog hM : 0 < M generalizing M
  · refine this (M := 1) (h₁.mono fun n hn ↦ hn.trans ?_) (h₂.mono fun n hn ↦ hn.trans ?_) one_pos
    all_goals
      have := hu n
      have := hv n
      gcongr <;> linarith
  -- Raabe's test applies to `u + K * v` for a small weight `K`.
  let K := (s - t) / M
  have hK : 0 < K := div_pos (sub_pos.2 hts) hM
  have hKM : K * M = s - t := div_mul_cancel₀ _ hM.ne'
  have hw (n : ℕ) : 0 ≤ u n + K * v n := add_nonneg (hu n) (mul_nonneg hK.le (hv n))
  have hsum : Summable fun n ↦ ‖u n + K * v n‖ := by
    refine summable_norm_of_mul_norm_succ_le ht ?_
    have hlarge : ∀ᶠ n : ℕ in atTop, M + K * M + K * t ≤ K * (1 - q) * n :=
      (tendsto_natCast_atTop_atTop.const_mul_atTop
        (mul_pos hK (sub_pos.2 hq))).eventually_ge_atTop _
    filter_upwards [h₁, h₂, hlarge, eventually_gt_atTop 0] with n hn₁ hn₂ hn hn0
    rw [Real.norm_of_nonneg (hw _), Real.norm_of_nonneg (hw _)]
    calc n * (u (n + 1) + K * v (n + 1))
        ≤ n * ((1 - s / n) * u n + M / n * v n + K * (M / n * u n + (q + M / n) * v n)) := by
          gcongr
      _ = (n - s + K * M) * u n + (M + K * M + K * q * n) * v n := by
          field_simp
          ring
      _ ≤ (n - t) * u n + (K * n - K * t) * v n := by
          rw [hKM, sub_add_sub_cancel]
          gcongr
          · exact hv n
          · linarith
      _ = (n - t) * (u n + K * v n) := by ring
  obtain ⟨hu', hv'⟩ := (summable_add_iff_of_nonneg hu
    (fun n ↦ mul_nonneg hK.le (hv n))).1 hsum.of_norm
  exact hu'.add ((summable_mul_left_iff hK.ne').1 hv')

end TauCeti

/-- If `n * z n` tends to `c` and `re c < r`, then `‖1 + z n‖ ≤ 1 + r / n` for all large `n`. -/
theorem Filter.Tendsto.eventually_norm_one_add_le_of_natCast_mul
    {𝕜 : Type*} [RCLike 𝕜] {z : ℕ → 𝕜}
    {c : 𝕜} {r : ℝ} (hz : Tendsto (fun n : ℕ ↦ (n : 𝕜) * z n) atTop (𝓝 c))
    (hr : RCLike.re c < r) : ∀ᶠ n : ℕ in atTop, ‖1 + z n‖ ≤ 1 + r / n := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hlim : Tendsto (fun n : ℕ ↦ RCLike.re ((n : 𝕜) * z n) +
      (n : ℝ)⁻¹ * ‖(n : 𝕜) * z n‖ ^ 2 / 2) atTop (𝓝 (RCLike.re c)) := by
    simpa using ((RCLike.continuous_re.tendsto c).comp hz).add
      ((hinv.mul (hz.norm.pow 2)).div_const 2)
  filter_upwards [hlim.eventually_le_const hr, eventually_gt_atTop 0] with n hn hn0
  have hn' : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  have h := RCLike.norm_one_add_ofReal_smul_le (n : ℝ)⁻¹ ((n : 𝕜) * z n)
  rw [smul_eq_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast, inv_mul_cancel_left₀ hn'] at h
  refine h.trans ?_
  rw [div_eq_mul_inv r]
  linarith only [mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr (Nat.cast_nonneg n))]
