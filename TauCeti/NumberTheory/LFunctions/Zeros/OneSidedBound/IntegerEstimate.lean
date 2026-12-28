/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Asymptotics.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Log.PowerDecay

/-!
# One-sided estimates from a second cutoff

An inequality at an integer cutoff has a main term controlled by the size of the lift count and
errors from two remainders evaluated at a much larger cutoff. Inverse-logarithmic decay at that
second cutoff gives a weighted error bound in terms of the initial cutoff. The long-cutoff
argument and the integer estimate follow `New.eventually_abs_primeRemainder_exp_le` and
`New.eventually_primeRemainder_natCast_le` in [`New/Reduction/OneSidedBound.lean` of
lsernau/grh-lean at `72fead1`](https://github.com/lsernau/grh-lean/blob/72fead1/grh/src/New/Reduction/OneSidedBound.lean).
-/

public section

open Filter Real Asymptotics
open scoped Topology

namespace TauCeti

private theorem eventually_le_of_log_rpow_decay {f : ℝ → ℝ} {B r c : ℝ}
    (hB : 0 ≤ B) (hr : 0 < r) (hc : 0 < c)
    (hf : f =O[atTop] (fun y ↦ log y ^ (-B))) :
    ∀ᶠ x : ℝ in atTop, f x ≤ c * x ^ r := by
  obtain ⟨K, hK, hk⟩ := hf.exists_nonneg
  filter_upwards [hk.bound, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_const_mul_rpow_le_rpow hr (K / c)] with x hx hl h
  rw [rpow_zero, mul_one] at h
  simp only [norm_eq_abs, abs_of_nonneg (rpow_nonneg (zero_le_one.trans hl) (-B))] at hx
  exact (le_abs_self _).trans <| hx.trans <| (mul_le_of_le_one_right hK
    (rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr hB))).trans ((div_le_iff₀' hc).mp h)

/-- At a fixed short-cutoff exponent `ε`, a power `k` in the input costs
`k * ε` in the conclusion. The unit rounding error in the scale does not
change the leading coefficient. For `δ > 0`, both long-cutoff terms are lower order when
`ε - δ B < -1/2 + k ε`. For `δ ≤ 0`, this gap gives a positive target exponent
and decay at the initial cutoff suffices. -/
theorem eventually_le_mul_rpow_natCast_of_two_cutoffs {R S : ℝ → ℝ}
    {C ε δ η B : ℝ} {k : ℕ} (hB₀ : 0 ≤ B) (hC : 0 ≤ C) (hε : 0 < ε) (hη : 0 < η)
    (hB : ε - δ * B < -(1 / 2) + k * ε)
    (hR : R =O[atTop] (fun y ↦ log y ^ (-B)))
    (hS : S =O[atTop] (fun y ↦ log y ^ (-B)))
    (hMain : ∀ᶠ n : ℕ in atTop, ∃ y > 0, ∃ L ≥ 0, ∃ m : ℝ,
      (n : ℝ) ^ δ - 1 ≤ log y ∧ L ≤ (n : ℝ) ^ ε + 1 ∧ √(n : ℝ) ≤ m ∧
      R n ≤ C * L ^ k / m + |R y| + L * |S y|) :
    ∀ᶠ n : ℕ in atTop, R n ≤ (C + η) * (n : ℝ) ^ (-(1 / 2) + k * ε) := by
  let r := -(1 / 2) + k * ε
  have hcast : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  by_cases hδ : 0 < δ
  case neg =>
    have hr : 0 < r := lt_of_le_of_lt
      (sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hδ) hB₀).trans hε.le)) hB
    exact hcast.eventually (eventually_le_of_log_rpow_decay hB₀ hr (by positivity) hR)
  have hpow : -δ * (B : ℝ) + max ε 0 < r := by
    rw [max_eq_left hε.le, neg_mul, add_comm, ← sub_eq_add_neg]
    exact hB
  have hlim : Tendsto (fun x : ℝ ↦ C * (1 + x ^ (-ε)) ^ k) atTop (𝓝 C) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_rpow_neg_atTop hε)).pow k)
  filter_upwards [hMain, hcast.eventually (eventually_gt_atTop 0),
    (hlim.comp hcast).eventually (gt_mem_nhds (lt_add_of_pos_right C (half_pos hη))),
    hcast.eventually (eventually_abs_add_mul_abs_le_mul_rpow_of_log_rpow_decay
      hB₀ hδ hpow (half_pos hη) hR hS)] with n hn hx hcoeff herr
  obtain ⟨y, hy, L, hL, m, hylog, hLmax, hm, hsum⟩ := hn
  simp only [Function.comp_apply] at hcoeff
  rw [sqrt_eq_rpow] at hm
  have hmain : C * L ^ k / m ≤ (C + η / 2) * (n : ℝ) ^ r := by
    calc
      _ ≤ C * ((n : ℝ) ^ ε + 1) ^ k / (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr
      _ = C * (1 + (n : ℝ) ^ (-ε)) ^ k * (n : ℝ) ^ r := by
        have he : (n : ℝ) ^ ε + 1 = (1 + (n : ℝ) ^ (-ε)) * (n : ℝ) ^ ε := by
          rw [rpow_neg hx.le, add_mul, one_mul, inv_mul_cancel₀ (by positivity)]
        rw [he, mul_pow, ← rpow_mul_natCast hx.le, mul_comm ε, rpow_add hx,
          rpow_neg hx.le (1 / 2)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff.le (by positivity)
  have herror := herr y hy hylog L hLmax
  have h : R n ≤ (C + η) * (n : ℝ) ^ r := by linarith only [hsum, hmain, herror]
  simpa only [r] using h

end TauCeti
