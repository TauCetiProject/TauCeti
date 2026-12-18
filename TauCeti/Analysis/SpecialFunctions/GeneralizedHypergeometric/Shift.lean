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

An upper and a lower parameter that are equal cancel up to a Gamma factor,
`𝐅(d, 𝐚; d, 𝐛; z) = Γ(d)⁻¹ 𝐅(𝐚; 𝐛; z)`, for all parameters
(`TauCeti.regularizedGeneralizedHypergeometric_cons_cons_self`).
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

/-- **Cancelling a common parameter**: an upper and a lower parameter equal to `d` cancel up to the
factor `Γ(d)⁻¹`, `𝐅(d, 𝐚; d, 𝐛; z) = Γ(d)⁻¹ 𝐅(𝐚; 𝐛; z)`, for all parameters and every `z`
(Mathlib's series when `p ≠ q + 1`, the principal branch when `p = q + 1`). At the poles
`d ∈ {0, −1, −2, …}` both sides are `0`. -/
theorem regularizedGeneralizedHypergeometric_cons_cons_self (d : ℂ) (a b : Multiset ℂ) (z : ℂ) :
    regularizedGeneralizedHypergeometric (d ::ₘ a) (d ::ₘ b) z =
      (Gamma d)⁻¹ * regularizedGeneralizedHypergeometric a b z := by
  -- the series: `(d)ₙ Γ(d + n)⁻¹ = Γ(d)⁻¹` for every `d`
  have hs (w : ℂ) :
      regularizedHGFun (d ::ₘ a) (d ::ₘ b) w = (Gamma d)⁻¹ * regularizedHGFun a b w := by
    rw [regularizedHGFun_eq_tsum, regularizedHGFun_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [regularizedHGFunCoeff_cons_cons, inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add d n]
    ring
  by_cases h : a.card = b.card + 1
  · have hc : (d ::ₘ a).card = (d ::ₘ b).card + 1 := by simp [h]
    by_cases hz : 1 - z ∈ slitPlane
    · -- `Γ(d)⁻¹ 𝐅(𝐚; 𝐛; ·)` is a principal continuation of the series of `𝐅(d, 𝐚; d, 𝐛; ·)`
      have hf := isPrincipalContinuation_regularizedGeneralizedHypergeometric h.le
      have hg : IsPrincipalContinuation (d ::ₘ a) (d ::ₘ b)
          fun w => (Gamma d)⁻¹ * regularizedGeneralizedHypergeometric a b w :=
        ⟨hf.differentiableOn.const_mul _, fun w hw => by rw [hs, hf.eqOn_ball hw]⟩
      exact hg.eqOn_regularizedGeneralizedHypergeometric hc hz
    · rw [regularizedGeneralizedHypergeometric_of_one_sub_notMem_slitPlane hc hz,
        regularizedGeneralizedHypergeometric_of_one_sub_notMem_slitPlane h hz, mul_zero]
  · rw [regularizedGeneralizedHypergeometric_of_card_ne (by simpa using h),
      regularizedGeneralizedHypergeometric_of_card_ne h, hs]

end TauCeti
