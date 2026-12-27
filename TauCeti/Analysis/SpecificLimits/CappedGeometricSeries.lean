/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Geometric series capped at one

For a nonnegative ratio below one, split the sum at the integer part of the crossing time
and interpolate the fractional part using Bernoulli's inequality. For negative ratios the
first term and the ordinary geometric series suffice.
-/

public section

open Finset Filter

namespace Real

/-- Capping at one preserves summability of a geometric series with any real coefficient. -/
theorem summable_min_one_mul_pow {c r : ℝ} (hr : |r| < 1) :
    Summable fun k : ℕ => min 1 (c * r ^ k) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg r) hr).mul_left |c|) ?_
  intro k
  rw [Real.norm_eq_abs, ← abs_pow, ← abs_mul]
  exact abs_le.mpr ⟨le_min ((neg_nonpos.mpr (abs_nonneg _)).trans zero_le_one)
    (neg_abs_le _), (min_le_right _ _).trans (le_abs_self _)⟩

/-- A convergent capped geometric series is eventually equal to the uncapped series. -/
theorem summable_min_one_mul_pow_iff {c r : ℝ} :
    (Summable fun k : ℕ => min 1 (c * r ^ k)) ↔ c = 0 ∨ |r| < 1 := by
  by_cases hc : c = 0
  · simp [hc]
  rw [or_iff_right hc]
  refine ⟨fun hs ↦ ?_, summable_min_one_mul_pow⟩
  have h : Summable fun k : ℕ ↦ c * r ^ k := by
    apply hs.congr_cofinite
    filter_upwards [hs.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)] with k hk
    exact min_eq_right (lt_of_not_ge fun he ↦ (not_lt_of_ge (le_min le_rfl he)) hk).le
  rw [summable_mul_left_iff hc, summable_geometric_iff_norm_lt_one, Real.norm_eq_abs] at h
  exact h

/-- Express the first tail term in terms of the offset from the crossing time. -/
private theorem mul_pow_succ_eq_mul_exp {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hne : r ≠ 1) (m : ℕ) :
    c * r ^ (m + 1) = r * Real.exp ((Real.log c / Real.log r⁻¹ - m) * Real.log r⁻¹) := by
  have hl : Real.log r⁻¹ ≠ 0 := by
    rw [Real.log_inv, neg_ne_zero]
    exact Real.log_ne_zero_of_pos_of_ne_one hr hne
  rw [sub_mul, div_mul_cancel₀ _ hl, Real.exp_sub, Real.exp_log hc, Real.exp_natCast_mul,
    Real.exp_log (inv_pos.mpr hr), inv_pow, div_inv_eq_mul, pow_succ]
  ring

/-- **Capped geometric series bound** in the core regime `1 < c` and `0 < r < 1`:
`∑' k, min 1 (c * r ^ k) ≤ log c / log r⁻¹ + 1 / (1 - r)`. -/
private theorem tsum_min_one_mul_pow_le_of_one_lt {c r : ℝ} (hc : 1 < c) (hr0 : 0 < r)
    (hr1 : r < 1) :
    ∑' k : ℕ, min 1 (c * r ^ k) ≤ Real.log c / Real.log r⁻¹ + 1 / (1 - r) := by
  set a : ℝ := r⁻¹
  have ha1 : 1 < a := one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩
  have ha0 : 0 < a := zero_lt_one.trans ha1
  have hloga : 0 < Real.log a := Real.log_pos ha1
  set L : ℝ := Real.log c / Real.log a
  have hL0 : 0 ≤ L := div_nonneg (Real.log_nonneg hc.le) hloga.le
  set m : ℕ := ⌊L⌋₊
  set θ : ℝ := L - m
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hL0)
  have hθ1 : θ ≤ 1 := by linarith [Nat.lt_floor_add_one L]
  have hs := summable_min_one_mul_pow (c := c) (by rwa [abs_of_pos hr0] : |r| < 1)
  have hhead : ∑ k ∈ range (m + 1), min 1 (c * r ^ k) ≤ (m : ℝ) + 1 :=
    (sum_le_sum fun _ _ => min_le_left _ _).trans_eq (by simp)
  have htail : ∑' k : ℕ, min 1 (c * r ^ (k + (m + 1))) ≤
      Real.exp (θ * Real.log a) / (a - 1) := by
    have hgeom := (summable_geometric_of_lt_one hr0.le hr1).mul_left (c * r ^ (m + 1))
    calc ∑' k : ℕ, min 1 (c * r ^ (k + (m + 1)))
        ≤ ∑' k : ℕ, (c * r ^ (m + 1)) * r ^ k :=
          (hs.comp_injective (add_left_injective (m + 1))).tsum_le_tsum
            (fun k => (min_le_right _ _).trans_eq (by rw [pow_add]; ring)) hgeom
      _ = c * r ^ (m + 1) * (1 - r)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
      _ = Real.exp (θ * Real.log a) / (a - 1) := by
          rw [mul_pow_succ_eq_mul_exp (zero_lt_one.trans hc) hr0 hr1.ne m]
          have h1r : 1 - r ≠ 0 := by linarith
          have ha1' : r⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr ha1.ne'
          simp only [a, θ, L]
          field_simp [hr0.ne', h1r, ha1']
  have hexp : Real.exp (θ * Real.log a) / (a - 1) ≤ 1 / (a - 1) + θ := by
    have hpos : 0 < a - 1 := sub_pos.mpr ha1
    rw [div_le_iff₀ hpos, add_mul, one_div_mul_cancel hpos.ne']
    have h := rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ a - 1) hθ0 hθ1
    rwa [show 1 + (a - 1) = a by ring, Real.rpow_def_of_pos ha0, mul_comm (Real.log a)] at h
  have hfrac : (1 : ℝ) + 1 / (a - 1) = 1 / (1 - r) := by
    have h1r : 1 - r ≠ 0 := by linarith
    have ha1' : r⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr ha1.ne'
    simp only [a]
    field_simp [hr0.ne', h1r, ha1']
    ring
  rw [← hs.sum_add_tsum_nat_add (m + 1)]
  linarith


/-- For any coefficient, the capped series is bounded by a logarithmic delay and a
geometric tail. When the ratio is outside the convergence interval, the nonsummable
series has totalized sum zero. -/
theorem tsum_min_one_mul_pow_le {c r : ℝ} (hr : r ≤ 1) :
    ∑' k : ℕ, min 1 (c * r ^ k) ≤ max 0 (Real.log c / Real.log r⁻¹) + 1 / (1 - r) := by
  have hmax := le_max_left (0 : ℝ) (Real.log c / Real.log r⁻¹)
  have hpos := add_nonneg hmax (one_div_nonneg.mpr (sub_nonneg.mpr hr))
  by_cases hs : Summable fun k : ℕ ↦ min 1 (c * r ^ k)
  · rcases summable_min_one_mul_pow_iff.mp hs with rfl | habs
    · simpa using hpos
    have hr1 := (abs_lt.mp habs).2
    have hb : ∑' k : ℕ, min 1 (c * r ^ k) ≤ min 1 c + c * r / (1 - r) := by
      rw [hs.tsum_eq_zero_add]
      simp only [pow_zero, mul_one]
      have hg := (summable_geometric_of_abs_lt_one habs).mul_left (c * r)
      refine add_le_add_right (((hs.comp_injective Nat.succ_injective).tsum_le_tsum
        (fun k => (min_le_right _ _).trans_eq (by rw [pow_succ']; ring)) hg).trans_eq ?_) _
      rw [tsum_mul_left, tsum_geometric_of_abs_lt_one habs, div_eq_mul_inv]
    by_cases hc : c ≤ 1
    · rw [min_eq_right hc] at hb
      refine hb.trans (le_add_of_nonneg_of_le hmax ?_)
      field_simp
      linarith
    push Not at hc
    rcases le_or_gt r 0 with hr0 | hr0
    · rw [min_eq_left hc.le] at hb
      refine hb.trans (le_add_of_nonneg_of_le hmax ?_)
      field_simp
      nlinarith
    exact (tsum_min_one_mul_pow_le_of_one_lt hc hr0 hr1).trans
      (add_le_add_left (le_max_right _ _) _)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact hpos

end Real
