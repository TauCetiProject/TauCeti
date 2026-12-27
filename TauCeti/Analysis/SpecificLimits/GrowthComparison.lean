/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Comparing growth rates of two sequences

The Poincaré–Perron theorem uses these results to compare the norms of the two characteristic
components of a solution to a second-order recurrence.

## Main results

Let `r < s`. Suppose that for every `δ > 0`, the real sequences `u` and `v` eventually satisfy
`u (n + 1) ≤ r * u n + δ * (u n + v n)` and `s * v n - δ * (u n + v n) ≤ v (n + 1)`.

* `tendsto_div_zero_of_growth_bounds_of_eventually_le_mul` shows that if
  `0 ≤ u n ≤ K * v n` eventually for some `K > 0`, then `u / v → 0`.
* `tendsto_div_zero_or_tendsto_div_zero_of_growth_bounds` shows that if `u n` and `v n` are
  eventually nonnegative and eventually not both zero, then `u / v → 0` or `v / u → 0`,
  with an eventually positive denominator.
-/

public section

open Filter Topology

namespace TauCeti

variable {u v : ℕ → ℝ} {r s : ℝ}

/-- Each cone `u ≤ K v` is eventually invariant when `u` grows at most by a factor near `r` and
`v` at least by a factor near `s > r`. -/
private theorem eventually_le_mul_succ (hrs : r < s) (hr : 0 ≤ r)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, u (n + 1) ≤ r * u n + δ * (u n + v n) ∧
      s * v n - δ * (u n + v n) ≤ v (n + 1)) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n in atTop, u n ≤ K * v n → u (n + 1) ≤ K * v (n + 1) := by
  have : 0 < s - r := sub_pos.2 hrs
  filter_upwards [h (K * (s - r) / (1 + K) ^ 2) (by positivity)] with n hn hc
  set δ := K * (s - r) / (1 + K) ^ 2 with hδ
  have : 0 ≤ δ := by positivity
  have hδK : δ * (1 + K) ^ 2 = K * (s - r) := by rw [hδ]; field_simp
  calc u (n + 1) ≤ r * u n + δ * (u n + v n) := hn.1
    _ ≤ r * (K * v n) + δ * (K * v n + v n) := by gcongr
    _ = K * (s * v n - δ * (K * v n + v n)) := by linear_combination v n * hδK
    _ ≤ K * (s * v n - δ * (u n + v n)) := by gcongr
    _ ≤ K * v (n + 1) := by gcongr; exact hn.2

/-- When `r < 0`, a nonnegative `u` is negligible relative to `v`. -/
private theorem eventually_le_mul_of_neg (hr : r < 0) (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, u (n + 1) ≤ r * u n + δ * (u n + v n) ∧
      s * v n - δ * (u n + v n) ≤ v (n + 1)) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ n in atTop, u n ≤ K * v n := by
  have hr' : 0 < -r := neg_pos.2 hr
  filter_upwards [h (-r * K / (1 + K)) (by positivity),
    (tendsto_add_atTop_nat 1).eventually hu] with n hn hun
  have hle : 0 ≤ -r / (1 + K) * (K * v n - u n) := by
    calc 0 ≤ r * u n + -r * K / (1 + K) * (u n + v n) := hun.trans hn.1
      _ = -r / (1 + K) * (K * v n - u n) := by field_simp; ring
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right hle (by positivity))

/-- Let `r < s`, and suppose that for every `δ > 0`, eventually
`u (n + 1) ≤ r u n + δ (u n + v n)` and `s v n - δ (u n + v n) ≤ v (n + 1)`. If eventually `0 ≤ u`
and `u ≤ K v` for some `K > 0`, then `u / v → 0`. -/
theorem tendsto_div_zero_of_growth_bounds_of_eventually_le_mul
    (hrs : r < s) (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, u (n + 1) ≤ r * u n + δ * (u n + v n) ∧
      s * v n - δ * (u n + v n) ≤ v (n + 1)) {K : ℝ} (hK : 0 < K)
    (hc : ∀ᶠ n in atTop, u n ≤ K * v n) : Tendsto (fun n => u n / v n) atTop (𝓝 0) := by
  have hv : ∀ᶠ n in atTop, 0 ≤ v n :=
    (hu.and hc).mono fun n hn => nonneg_of_mul_nonneg_right (hn.1.trans hn.2) hK
  have hw : ∀ᶠ n in atTop, 0 ≤ u n / v n := (hu.and hv).mono fun n hn => div_nonneg hn.1 hn.2
  have hwK : ∀ᶠ n in atTop, u n / v n ≤ K := by
    filter_upwards [hc, hv] with n hn hvn using div_le_of_le_mul₀ hvn hK.le (by linarith)
  refine tendsto_order.2 ⟨fun a ha => hw.mono fun n hn => ha.trans_le hn, fun ε hε => ?_⟩
  rcases lt_or_ge r 0 with hr | hr
  · filter_upwards [eventually_le_mul_of_neg hr hu h (half_pos hε), hv] with n hn hvn
    exact (div_le_of_le_mul₀ hvn (half_pos hε).le hn).trans_lt (half_lt_self hε)
  have : 0 < s - r := sub_pos.2 hrs
  -- With `d = (s - r) ε / (2 (1 + ε))` the quotients satisfy `w' ≤ (r w + d) / (s - d)`.
  set d := (s - r) * ε / (2 * (1 + ε)) with hd
  have hd₀ : 0 < d := by positivity
  have hdr : d * (2 + ε) = ε * (s - r - d) := by rw [hd]; field_simp; ring
  have hsrd : 0 < s - r - d := pos_of_mul_pos_right (hdr ▸ by positivity) hε.le
  have hsd : 0 < s - d := by linarith
  have hstep : ∀ᶠ n in atTop,
      u (n + 1) / v (n + 1) ≤ r / (s - d) * (u n / v n) + d / (s - d) := by
    filter_upwards [h (d / (1 + K)) (by positivity), hc, hv, hu,
      (tendsto_add_atTop_nat 1).eventually hu] with n hn hcn hvn hun hun'
    -- where `u (n + 1) / v (n + 1) = 0` the bound holds as its right side is nonnegative
    by_cases h0 : u (n + 1) / v (n + 1) = 0
    · rw [h0]
      exact add_nonneg (mul_nonneg (div_nonneg hr hsd.le) (div_nonneg hun hvn))
        (div_nonneg hd₀.le hsd.le)
    replace hvn : 0 < v n := hvn.lt_of_ne fun hv0 => h0 <| by
      have hu0 : u n = 0 := le_antisymm (by simpa [← hv0] using hcn) hun
      rw [le_antisymm (by simpa [hu0, ← hv0] using hn.1) hun', zero_div]
    have he : d / (1 + K) * (u n + v n) ≤ d * v n := by
      calc d / (1 + K) * (u n + v n) ≤ d / (1 + K) * (K * v n + v n) := by gcongr
        _ = d * v n := by field_simp; ring
    have hv' : (s - d) * v n ≤ v (n + 1) := by linarith [hn.2]
    calc u (n + 1) / v (n + 1) ≤ (r * u n + d * v n) / ((s - d) * v n) := by
          gcongr
          linarith [hn.1]
      _ = r / (s - d) * (u n / v n) + d / (s - d) := by field_simp
  have hlim := limsup_le_div_one_sub_of_le_mul_add
    (isCoboundedUnder_le_of_eventually_le atTop hw) (div_nonneg hr hsd.le)
    ((div_lt_one hsd).2 (by linarith)) hstep
  refine eventually_lt_of_limsup_lt (hlim.trans_lt ?_) (isBoundedUnder_of_eventually_le hwK)
  have hq : d / (s - d) / (1 - r / (s - d)) = d / (s - r - d) := by
    rw [one_sub_div hsd.ne', div_div_div_cancel_right₀ hsd.ne']
    congr 1
    ring
  rw [hq, div_lt_iff₀ hsrd, ← hdr]
  nlinarith

/-- Let `r < s`, and suppose that for every `δ > 0`, eventually
`u (n + 1) ≤ r u n + δ (u n + v n)` and `s v n - δ (u n + v n) ≤ v (n + 1)`. If `u` and `v` are
eventually nonnegative and eventually not both zero, then one of them is eventually positive and
the other is negligible relative to it: `u / v → 0` or `v / u → 0`. -/
theorem tendsto_div_zero_or_tendsto_div_zero_of_growth_bounds
    (hrs : r < s) (hu : ∀ᶠ n in atTop, 0 ≤ u n)
    (hv : ∀ᶠ n in atTop, 0 ≤ v n) (huv : ∀ᶠ n in atTop, 0 < u n + v n)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, u (n + 1) ≤ r * u n + δ * (u n + v n) ∧
      s * v n - δ * (u n + v n) ≤ v (n + 1)) :
    ((∀ᶠ n in atTop, 0 < v n) ∧ Tendsto (fun n => u n / v n) atTop (𝓝 0)) ∨
      (∀ᶠ n in atTop, 0 < u n) ∧ Tendsto (fun n => v n / u n) atTop (𝓝 0) := by
  by_cases hK : ∃ K > 0, ∃ᶠ n in atTop, u n ≤ K * v n
  · obtain ⟨K, hK, hf⟩ := hK
    have hc : ∀ᶠ n in atTop, u n ≤ K * v n := by
      rcases lt_or_ge r 0 with hr | hr
      · exact eventually_le_mul_of_neg hr hu h hK
      obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_le_mul_succ hrs hr h hK)
      obtain ⟨m, hm, hum⟩ := frequently_atTop.1 hf N
      exact eventually_atTop.2 ⟨m, fun n hn =>
        Nat.le_induction hum (fun k hk ih => hN k (hm.trans hk) ih) n hn⟩
    have hv' : ∀ᶠ n in atTop, 0 < v n := by
      filter_upwards [hc, huv, hv] with n hn hn' hvn
      refine hvn.lt_of_ne fun h0 => ?_
      rw [← h0] at hn hn'
      linarith
    exact .inl ⟨hv', tendsto_div_zero_of_growth_bounds_of_eventually_le_mul hrs hu h hK hc⟩
  · push Not at hK
    have hu' : ∀ᶠ n in atTop, 0 < u n :=
      ((hK 1 one_pos).and hv).mono fun n hn => (mul_nonneg one_pos.le hn.2).trans_lt hn.1
    refine .inr ⟨hu', tendsto_order.2 ⟨fun a ha => (hv.and hu').mono fun n hn =>
      ha.trans_le (div_nonneg hn.1 hn.2.le), fun ε hε => ?_⟩⟩
    filter_upwards [hK ε⁻¹ (inv_pos.2 hε), hu'] with n hn hn'
    rwa [div_lt_iff₀ hn', ← inv_mul_lt_iff₀ hε]

end TauCeti
