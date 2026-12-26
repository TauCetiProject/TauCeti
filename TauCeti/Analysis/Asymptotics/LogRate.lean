/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Filter.IsBounded

/-!
# Exponential rates of positive real sequences

A sequence of positive real numbers `a n` has exponential rate `l`, that is
`(1 / n) log (a n) → l`, exactly when for every `ε > 0` it lies between `e^{n (l - ε)}` and
`e^{n (l + ε)}` up to constant factors. The bounds hold for all `n` at once, which is the form in
which rates are multiplied and compared.

## Main results

* `TauCeti.tendsto_const_mul_exp_neg_atTop_nhds_zero`: `c e^{-n δ} → 0` for `δ > 0`.
* `TauCeti.exists_le_mul_exp_of_eventually_log_le`: an upper bound for the logarithms that holds
  eventually gives an exponential bound at all times.
* `TauCeti.eventually_inv_mul_log_lt_of_le_mul_exp`: an exponential bound at all large times bounds
  the logarithms eventually.
* `TauCeti.tendsto_inv_mul_log_of_forall_exists_eventually`: two-sided exponential bounds at all
  large times give the rate.
* `TauCeti.tendsto_inv_mul_log_iff`: the characterization of the rate by two-sided bounds.
* `TauCeti.exists_forall_le_mul_exp_of_tendsto`: common constants for finitely many sequences.
-/

public section

open Filter Topology

namespace TauCeti

variable {a : ℕ → ℝ} {l : ℝ}

/-- For `δ > 0` the sequence `c e^{-n δ}` tends to `0`. -/
theorem tendsto_const_mul_exp_neg_atTop_nhds_zero (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ c * Real.exp (-(n * δ))) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)).const_mul c

/-- If `(1 / n) log (a n) ≤ s` for all large `n`, then `a n ≤ C e^{n s}` for some `C > 0` and
all `n`. The terms may vanish or be negative. -/
theorem exists_le_mul_exp_of_eventually_log_le {s : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * Real.log (a n) ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, a n ≤ C * Real.exp (n * s) := by
  have hb : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ ↦ a n * Real.exp (-(n * s)) := by
    refine ⟨1, eventually_map.2 ?_⟩
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [inv_mul_le_iff₀ hn0'] at hn
    calc a n * Real.exp (-(n * s)) ≤ Real.exp (n * s) * Real.exp (-(n * s)) := by
          gcongr
          exact (Real.le_exp_log _).trans (Real.exp_le_exp.2 hn)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  obtain ⟨C, hC⟩ := hb.bddAbove_range
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun n ↦ ?_⟩
  have hn : a n * Real.exp (-(n * s)) ≤ max C 1 := (hC ⟨n, rfl⟩).trans (le_max_left _ _)
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hn

/-- If `a n` is positive and at most `C e^{n s}` for all large `n`, then for every `b > s` the
numbers `(1 / n) log (a n)` are eventually less than `b`. -/
theorem eventually_inv_mul_log_lt_of_le_mul_exp {C s b : ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (h : ∀ᶠ n : ℕ in atTop, a n ≤ C * Real.exp (n * s)) (hb : s < b) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * Real.log (a n) < b := by
  have hlim : Tendsto (fun n : ℕ ↦ Real.log C / n + s) atTop (𝓝 s) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).add_const s
  filter_upwards [ha, h, hlim.eventually_lt_const hb, eventually_gt_atTop 0] with n ha hn hbn hn0
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hC : 0 < C := pos_of_mul_pos_left (ha.trans_le hn) (Real.exp_pos _).le
  have hlog := Real.log_le_log ha hn
  rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  refine lt_of_le_of_lt ?_ hbn
  rwa [inv_mul_le_iff₀ hn0', mul_add, mul_div_cancel₀ _ hn0'.ne']

/-- If for every `ε > 0` there is `C > 0` with `a n ≤ C e^{n (l + ε)}` and
`e^{n (l - ε)} ≤ C a n` for all large `n`, then `(1 / n) log (a n) → l`. -/
theorem tendsto_inv_mul_log_of_forall_exists_eventually
    (h : ∀ ε > 0, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      a n ≤ C * Real.exp (n * (l + ε)) ∧ Real.exp (n * (l - ε)) ≤ C * a n) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (a n)) atTop (𝓝 l) := by
  have ha : ∀ᶠ n in atTop, 0 < a n := by
    obtain ⟨C, hC, hn⟩ := h 1 one_pos
    exact hn.mono fun n hn ↦ pos_of_mul_pos_right ((Real.exp_pos _).trans_le hn.2) hC.le
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · -- The lower bound is the upper bound for the inverses.
    obtain ⟨C, -, hn⟩ := h ((l - b) / 2) (by linarith)
    have hinv : ∀ᶠ n : ℕ in atTop, (a n)⁻¹ ≤ C * Real.exp (n * -(l - (l - b) / 2)) := by
      filter_upwards [ha, hn] with n ha hn
      rw [mul_neg, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
        inv_mul_le_iff₀ ha]
      linarith [hn.2]
    filter_upwards [eventually_inv_mul_log_lt_of_le_mul_exp (b := -b)
      (ha.mono fun _ ↦ inv_pos.2) hinv (by linarith)] with n hn
    rwa [Real.log_inv, mul_neg, neg_lt_neg_iff] at hn
  · obtain ⟨C, -, hn⟩ := h ((b - l) / 2) (by linarith)
    exact eventually_inv_mul_log_lt_of_le_mul_exp ha (hn.mono fun _ ↦ And.left) (by linarith)

/-- **Rates and exponential bounds.** A sequence of positive numbers satisfies
`(1 / n) log (a n) → l` if and only if for every `ε > 0` there is `C > 0` with
`a n ≤ C e^{n (l + ε)}` and `e^{n (l - ε)} ≤ C a n` for all `n`. -/
theorem tendsto_inv_mul_log_iff (ha : ∀ n, 0 < a n) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (a n)) atTop (𝓝 l) ↔
      ∀ ε > 0, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        a n ≤ C * Real.exp (n * (l + ε)) ∧ Real.exp (n * (l - ε)) ≤ C * a n := by
  refine ⟨fun h ε hε ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨C₁, hC₁, h₁⟩ := exists_le_mul_exp_of_eventually_log_le
      (h.eventually_le_const (lt_add_of_pos_right l hε))
    obtain ⟨C₂, -, h₂⟩ := exists_le_mul_exp_of_eventually_log_le (a := fun n ↦ (a n)⁻¹)
      (s := -(l - ε)) <| by
        filter_upwards [h.eventually_const_le (sub_lt_self l hε)] with n hn
        rw [Real.log_inv, mul_neg]
        exact neg_le_neg hn
    refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun n ↦ ⟨(h₁ n).trans ?_, ?_⟩⟩
    · gcongr
      exact le_max_left _ _
    · have h := h₂ n
      rw [mul_neg, Real.exp_neg, ← div_eq_mul_inv, inv_eq_one_div,
        div_le_div_iff₀ (ha n) (Real.exp_pos _), one_mul] at h
      refine h.trans ?_
      have := (ha n).le
      gcongr
      exact le_max_right _ _
  · refine tendsto_inv_mul_log_of_forall_exists_eventually fun ε hε ↦ ?_
    obtain ⟨C, hC, hn⟩ := h ε hε
    exact ⟨C, hC, .of_forall hn⟩

/-- Finitely many sequences `a i` of positive numbers with rates `l i` satisfy the bounds of
`TauCeti.tendsto_inv_mul_log_iff` with a common constant. -/
theorem exists_forall_le_mul_exp_of_tendsto {ι : Type*} [Finite ι] {a : ι → ℕ → ℝ} {l : ι → ℝ}
    (ha : ∀ i n, 0 < a i n)
    (h : ∀ i, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (a i n)) atTop (𝓝 (l i))) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ i n,
      a i n ≤ C * Real.exp (n * (l i + ε)) ∧ Real.exp (n * (l i - ε)) ≤ C * a i n := by
  choose C _ hC using fun i ↦ (tendsto_inv_mul_log_iff (ha i)).1 (h i) ε hε
  obtain ⟨D, hD⟩ := Finite.exists_le C
  have hle (i) : C i ≤ max D 1 := (hD i).trans (le_max_left _ _)
  exact ⟨max D 1, by positivity, fun i n ↦ ⟨(hC i n).1.trans (by gcongr; exact hle i),
    (hC i n).2.trans (mul_le_mul_of_nonneg_right (hle i) (ha i n).le)⟩⟩

end TauCeti
