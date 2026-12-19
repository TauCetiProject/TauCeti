/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Parameter shifts of the principal branch of `ₚF_q`

For `p ≤ q + 1`, the shifts of `Complex.regularizedHGFun` extend to identities of
`Complex.regularizedGeneralizedHypergeometric` on the whole plane when `p ≤ q` and on the
cut plane when `p = q + 1`, by analytic continuation from the unit disk. Both shifts select
an upper parameter; only the lower shift also needs a lower parameter. Neither divides by a
parameter, so they transport estimates from the region of validity of Euler's integral even
to poles of the Gamma factors.

These are the analogues of DLMF 15.5.15 and 15.5.16_5 for the regularized `ₚF_q`.
-/

public section

open Complex

namespace TauCeti

/-- Raise a lower parameter `b₀` by one in both terms, also raising the upper parameter `a₁`
in the second term. This holds for all parameters, on the cut plane when `p = q + 1` and on
the entire plane when `p ≤ q`. -/
theorem regularizedGeneralizedHypergeometric_shift_bottom {a₁ b₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : a.card = b.card + 1 → 1 - z ∈ slitPlane) :
    regularizedGeneralizedHypergeometric (a₁ ::ₘ a) (b₀ ::ₘ b) z =
      (b₀ - a₁) * regularizedGeneralizedHypergeometric (a₁ ::ₘ a) ((b₀ + 1) ::ₘ b) z +
        a₁ * regularizedGeneralizedHypergeometric ((a₁ + 1) ::ₘ a) ((b₀ + 1) ::ₘ b) z := by
  rcases h.lt_or_eq with h | h
  · have hf (x y : ℂ) := analyticOnNhd_regularizedHGFun_of_card_le
      (a := x ::ₘ a) (b := y ::ₘ b) (by simpa using Nat.lt_succ_iff.mp h)
    simp (disch := simp [h.ne]) only [regularizedGeneralizedHypergeometric_of_card_ne]
    refine congrFun ((hf a₁ b₀).eq_of_eventuallyEq
      ((analyticOnNhd_const.mul (hf _ _)).add (analyticOnNhd_const.mul (hf _ _))) (z₀ := 0) ?_) z
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    exact regularizedHGFun_shift_bottom h.le (mem_ball_zero_iff.mp hw)
  · have hf (x : ℂ) := isPrincipalContinuation_regularizedGeneralizedHypergeometric
      (a := x ::ₘ a) (b := (b₀ + 1) ::ₘ b) (by simp [h])
    exact ((hf a₁).shift_bottom h.le (hf (a₁ + 1))).eqOn_regularizedGeneralizedHypergeometric
      (by simp [h]) (hz h)

/-- Raise an upper parameter `a₀` by one in both terms. The correction term shifts every
other parameter and has a factor `z` times the product of the remaining upper parameters.
This holds on the cut plane when `p = q + 1` and on the entire plane when `p ≤ q`. -/
theorem regularizedGeneralizedHypergeometric_shift_top {a₀ : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card) {z : ℂ} (hz : a.card = b.card → 1 - z ∈ slitPlane) :
    regularizedGeneralizedHypergeometric (a₀ ::ₘ a) b z =
      regularizedGeneralizedHypergeometric ((a₀ + 1) ::ₘ a) b z -
        z * a.prod * regularizedGeneralizedHypergeometric ((a₀ + 1) ::ₘ a.map (· + 1))
          (b.map (· + 1)) z := by
  rcases Nat.eq_zero_or_pos b.card with hb | hb
  · have ha := Nat.eq_zero_of_le_zero (h.trans_eq hb)
    have hz' := hz (ha.trans hb.symm)
    rw [Multiset.card_eq_zero.mp ha, Multiset.card_eq_zero.mp hb]
    simp only [Multiset.cons_zero, Multiset.map_zero, Multiset.prod_zero, mul_one,
      regularizedGeneralizedHypergeometric_singleton_zero _ hz']
    rw [show -a₀ = 1 + -(a₀ + 1) by ring, cpow_add _ _ (slitPlane_ne_zero hz'), cpow_one,
      one_sub_mul]
  obtain ⟨b₀, hb₀⟩ := Multiset.card_pos_iff_exists_mem.mp hb
  obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem hb₀
  rw [Multiset.map_cons]
  simp only [Multiset.card_cons] at h hz
  rcases h.lt_or_eq with h | h
  · have hf (x : ℂ) := analyticOnNhd_regularizedHGFun_of_card_le
      (a := x ::ₘ a) (b := b₀ ::ₘ b) (by simpa using Nat.lt_succ_iff.mp h)
    have hg := analyticOnNhd_regularizedHGFun_of_card_le
      (a := (a₀ + 1) ::ₘ a.map (· + 1)) (b := (b₀ + 1) ::ₘ b.map (· + 1))
      (by simpa using Nat.lt_succ_iff.mp h)
    simp (disch := simp [h.ne]) only [regularizedGeneralizedHypergeometric_of_card_ne]
    refine congrFun ((hf a₀).eq_of_eventuallyEq
      ((hf _).sub ((analyticOnNhd_id.mul analyticOnNhd_const).mul hg)) (z₀ := 0) ?_) z
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with w hw
    exact regularizedHGFun_shift_top h.le (mem_ball_zero_iff.mp hw)
  · have hf := isPrincipalContinuation_regularizedGeneralizedHypergeometric
      (a := (a₀ + 1) ::ₘ a) (b := b₀ ::ₘ b) (by simp [h])
    exact (hf.shift_top h.le (isPrincipalContinuation_regularizedGeneralizedHypergeometric
      (by simp [h]))).eqOn_regularizedGeneralizedHypergeometric (by simp [h]) (hz h)

/-- Increase the gap between a lower parameter `y` and an upper parameter `x` by one in
both terms, replacing the pair by `(x, y + 1)` and `(x + 1, y + 2)` respectively. -/
theorem regularizedGeneralizedHypergeometric_shift_gap {x y : ℂ} {a b : Multiset ℂ}
    (h : a.card ≤ b.card + 1) {z : ℂ} (hz : a.card = b.card + 1 → 1 - z ∈ slitPlane) :
    regularizedGeneralizedHypergeometric (x ::ₘ a) (y ::ₘ b) z =
      y * regularizedGeneralizedHypergeometric (x ::ₘ a) ((y + 1) ::ₘ b) z +
        z * (x * a.prod) * regularizedGeneralizedHypergeometric ((x + 1) ::ₘ a.map (· + 1))
          ((y + 1 + 1) ::ₘ b.map (· + 1)) z := by
  rw [regularizedGeneralizedHypergeometric_shift_bottom h hz]
  have ht := regularizedGeneralizedHypergeometric_shift_top (a₀ := x) (a := a)
    (b := (y + 1) ::ₘ b) (by simpa using h) (z := z) (by simpa using hz)
  rw [Multiset.map_cons] at ht
  linear_combination -x * ht

end TauCeti
