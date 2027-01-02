/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Multiplicative functions on nonnegative time

A function turning addition of nonnegative times into multiplication is determined by its
first-order behavior at zero. This is useful for generating functions of convolution semigroups.
The proof of `TauCeti.eq_exp_mul_of_add_eq_mul_of_tendsto_div` subdivides each time into
equal pieces and uses Mathlib's exponential limit `Real.tendsto_one_add_pow_exp_of_tendsto`.

For a two-state semigroup with row sums one, `TauCeti.twoState_transition_of_tendsto_div`
determines the off-diagonal entries from their right-hand slopes at zero when the slopes
have nonzero sum. This identifies the transition probabilities of two-state Markov chains.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti

/-- A multiplicative function on nonnegative time with initial value one and right-hand slope
`a` at zero is `t ↦ exp (a * t)`. No positivity or continuity away from zero is assumed. -/
theorem eq_exp_mul_of_add_eq_mul_of_tendsto_div {f : ℝ≥0 → ℝ} {a : ℝ}
    (h0 : f 0 = 1) (hadd : ∀ s t, f (s + t) = f s * f t)
    (ha : Tendsto (fun h : ℝ≥0 ↦ (f h - 1) / (h : ℝ)) (𝓝[>] 0) (𝓝 a))
    (t : ℝ≥0) : f t = Real.exp (a * t) := by
  by_cases ht : t = 0
  · simp [ht, h0]
  have hpow (s : ℝ≥0) (n : ℕ) : f (n * s) = f s ^ n := by
    induction n with
    | zero => simp [h0]
    | succ n ih => simpa [Nat.cast_add, add_mul, pow_succ] using
        (hadd (n * s) s).trans (congrArg (fun x ↦ x * f s) ih)
  have htime : Tendsto (fun n : ℕ ↦ t / n) atTop (𝓝[>] (0 : ℝ≥0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat t, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact_mod_cast div_pos (pos_iff_ne_zero.mpr ht : 0 < t)
      (by exact_mod_cast hn : (0 : ℝ≥0) < n)
  have hslope := (ha.comp htime).mul_const (t : ℝ)
  have hscaled : Tendsto (fun n : ℕ ↦ (n : ℝ) * (f (t / n) - 1)) atTop
      (𝓝 (a * t)) := by
    apply hslope.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]
    push_cast
    field_simp
  have hlimit := Real.tendsto_one_add_pow_exp_of_tendsto hscaled
  have heq : (fun n : ℕ ↦ (1 + (f (t / n) - 1)) ^ n) =ᶠ[atTop] fun _ ↦ f t := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [add_sub_cancel, ← hpow]
    congr 1
    exact mul_div_cancel₀ t (by exact_mod_cast hn.ne')
  exact tendsto_nhds_unique tendsto_const_nhds (hlimit.congr' heq)

/-- Suppose the off-diagonal entries `p` and `q` of a two-state semigroup with row sums one
satisfy `p s / s → a` and `q s / s → b` as `s` decreases to zero. If `a + b ≠ 0`, the
composition laws determine `p` by the formula below. Swap the entries and slopes to obtain `q`. -/
theorem twoState_transition_of_tendsto_div {p q : ℝ≥0 → ℝ} {a b : ℝ}
    (hp : ∀ s u, p (s + u) = (1 - p s) * p u + p s * (1 - q u))
    (hq : ∀ s u, q (s + u) = (1 - q s) * q u + q s * (1 - p u))
    (dp : Tendsto (fun s ↦ p s / (s : ℝ)) (𝓝[>] 0) (𝓝 a))
    (dq : Tendsto (fun s ↦ q s / (s : ℝ)) (𝓝[>] 0) (𝓝 b))
    (hab : a + b ≠ 0) (t : ℝ≥0) :
    p t = a / (a + b) * (1 - Real.exp (-((a + b) * t))) := by
  -- The determinant is multiplicative and nonzero near zero, so its value at zero is one.
  let D := fun s ↦ 1 - (p s + q s)
  have hmul (s u) : D (s + u) = D s * D u := by
    simp only [D, hp, hq]
    ring
  have hzero : D 0 = 1 := by
    have hc : Tendsto (fun s : ℝ≥0 ↦ (s : ℝ)) (𝓝[>] 0) (𝓝 0) :=
      NNReal.continuous_coe.continuousWithinAt
    have hlim : Tendsto (fun s ↦ p s + q s) (𝓝[>] 0) (𝓝 0) := by
      have h := (dp.add dq).mul hc
      rw [mul_zero] at h
      apply h.congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [← add_div, div_mul_cancel₀ _ (NNReal.coe_ne_zero.mpr (ne_of_gt hs))]
    obtain ⟨s, hs⟩ := (hlim.eventually (gt_mem_nhds zero_lt_one)).exists
    apply mul_right_cancel₀ (show D s ≠ 0 from (sub_pos.mpr hs).ne')
    rw [← hmul, zero_add, one_mul]
  have hd := eq_exp_mul_of_add_eq_mul_of_tendsto_div (a := -(a + b)) hzero hmul
    (by simpa only [D, sub_sub_cancel_left, neg_div, add_div] using (dp.add dq).neg) t
  dsimp only [D] at hd
  -- Commuting two time steps gives detailed balance by taking the short-time limit.
  have hbal : p t * b = q t * a := by
    have he (s : ℝ≥0) : p t * q s = q t * p s := by
      have h := hp t s
      rw [add_comm t s, hp] at h
      linarith
    have hlim := dq.const_mul (p t)
    apply tendsto_nhds_unique _ (dp.const_mul (q t))
    simpa only [← mul_div_assoc, he] using hlim
  rw [neg_mul] at hd
  rw [← hd]
  field_simp
  linarith

end TauCeti
