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

Suppose that up to errors negligible relative to `u n + v n`, the next term of `u` is at most
`r * u n` and the next term of `v` is at least `s * v n`, where `0 ≤ r < s`. For nonnegative
sequences this forces one to dominate the other. The proof uses eventual invariance of each
region `u n ≤ K * v n` for `K > 0`.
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

/-- Under the separated growth bounds, if `u ≤ K v` eventually, then `u / v → 0`. -/
theorem tendsto_div_zero_of_growth_bounds_of_eventually_le_mul
    (hrs : r < s) (hr : 0 ≤ r) (hu : ∀ n, 0 ≤ u n)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, u (n + 1) ≤ r * u n + δ * (u n + v n) ∧
      s * v n - δ * (u n + v n) ≤ v (n + 1)) {K : ℝ} (hK : 0 < K)
    (hc : ∀ᶠ n in atTop, u n ≤ K * v n) : Tendsto (fun n => u n / v n) atTop (𝓝 0) := by
  have hv : ∀ᶠ n in atTop, 0 ≤ v n :=
    hc.mono fun n hn => nonneg_of_mul_nonneg_right ((hu n).trans hn) hK
  have hw : ∀ᶠ n in atTop, 0 ≤ u n / v n := hv.mono fun n hn => div_nonneg (hu n) hn
  have hwK : ∀ᶠ n in atTop, u n / v n ≤ K := by
    filter_upwards [hc, hv] with n hn hvn using div_le_of_le_mul₀ hvn hK.le (by linarith)
  refine tendsto_order.2 ⟨fun a ha => hw.mono fun n hn => ha.trans_le hn, fun ε hε => ?_⟩
  have : 0 < s - r := sub_pos.2 hrs
  -- With `d = (s - r) ε / (2 (1 + ε))` the quotients satisfy `w' ≤ (r w + d) / (s - d)`.
  set d := (s - r) * ε / (2 * (1 + ε)) with hd
  have hd₀ : 0 < d := by positivity
  have hdr : d * (2 + ε) = ε * (s - r - d) := by rw [hd]; field_simp; ring
  have hsrd : 0 < s - r - d := pos_of_mul_pos_right (hdr ▸ by positivity) hε.le
  have hsd : 0 < s - d := by linarith
  have hstep : ∀ᶠ n in atTop,
      u (n + 1) / v (n + 1) ≤ r / (s - d) * (u n / v n) + d / (s - d) := by
    filter_upwards [h (d / (1 + K)) (by positivity), hc, hv] with n hn hcn hvn
    -- where `u (n + 1) / v (n + 1) = 0` the bound holds as its right side is nonnegative
    by_cases h0 : u (n + 1) / v (n + 1) = 0
    · rw [h0]
      exact add_nonneg (mul_nonneg (div_nonneg hr hsd.le) (div_nonneg (hu n) hvn))
        (div_nonneg hd₀.le hsd.le)
    replace hvn : 0 < v n := hvn.lt_of_ne fun hv0 => h0 <| by
      have hun : u n = 0 := le_antisymm (by simpa [← hv0] using hcn) (hu n)
      rw [le_antisymm (by simpa [hun, ← hv0] using hn.1) (hu (n + 1)), zero_div]
    have he : d / (1 + K) * (u n + v n) ≤ d * v n := by
      calc d / (1 + K) * (u n + v n) ≤ d / (1 + K) * (K * v n + v n) := by gcongr
        _ = d * v n := by field_simp; ring
    have hv' : (s - d) * v n ≤ v (n + 1) := by linarith [hn.2]
    calc u (n + 1) / v (n + 1) ≤ (r * u n + d * v n) / ((s - d) * v n) := by
          gcongr
          · have := hu n; positivity
          · linarith [hn.1]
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

/-- Under the separated growth bounds, if the sequences are eventually never simultaneously
zero, one is eventually positive and the other is negligible relative to it. -/
theorem tendsto_div_zero_or_tendsto_div_zero_of_growth_bounds
    (hrs : r < s) (hr : 0 ≤ r) (hu : ∀ n, 0 ≤ u n)
    (hv : ∀ n, 0 ≤ v n) (huv : ∀ᶠ n in atTop, 0 < u n + v n)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, u (n + 1) ≤ r * u n + δ * (u n + v n) ∧
      s * v n - δ * (u n + v n) ≤ v (n + 1)) :
    ((∀ᶠ n in atTop, 0 < v n) ∧ Tendsto (fun n => u n / v n) atTop (𝓝 0)) ∨
      (∀ᶠ n in atTop, 0 < u n) ∧ Tendsto (fun n => v n / u n) atTop (𝓝 0) := by
  by_cases hK : ∃ K > 0, ∃ᶠ n in atTop, u n ≤ K * v n
  · obtain ⟨K, hK, hf⟩ := hK
    have hc : ∀ᶠ n in atTop, u n ≤ K * v n := by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_le_mul_succ hrs hr h hK)
      obtain ⟨m, hm, hum⟩ := frequently_atTop.1 hf N
      exact eventually_atTop.2 ⟨m, fun n hn =>
        Nat.le_induction hum (fun k hk ih => hN k (hm.trans hk) ih) n hn⟩
    have hv' : ∀ᶠ n in atTop, 0 < v n := by
      filter_upwards [hc, huv] with n hn hn'
      refine (hv n).lt_of_ne fun h0 => ?_
      rw [← h0] at hn hn'
      linarith
    exact .inl ⟨hv', tendsto_div_zero_of_growth_bounds_of_eventually_le_mul hrs hr hu h hK hc⟩
  · push Not at hK
    have hu' : ∀ᶠ n in atTop, 0 < u n :=
      (hK 1 one_pos).mono fun n hn => (mul_nonneg one_pos.le (hv n)).trans_lt hn
    refine .inr ⟨hu', tendsto_order.2 ⟨fun a ha => .of_forall fun n =>
      ha.trans_le (div_nonneg (hv n) (hu n)), fun ε hε => ?_⟩⟩
    filter_upwards [hK ε⁻¹ (inv_pos.2 hε), hu'] with n hn hn'
    rwa [div_lt_iff₀ hn', ← inv_mul_lt_iff₀ hε]

end TauCeti
