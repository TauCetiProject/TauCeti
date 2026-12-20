/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.SpecificLimits.Basic

/-!
# The Poincaré–Perron theorem for second-order recurrences

Let `x` be a solution, for large `n`, of the recurrence

`x (n + 2) + f n * x (n + 1) + g n * x n = 0`

over a normed field, where `f n → -(ρ₁ + ρ₂)` and `g n → ρ₁ ρ₂`, so that `ρ₁`, `ρ₂` are the roots
of the limiting characteristic polynomial `t² - (ρ₁ + ρ₂) t + ρ₁ ρ₂`. If `‖ρ₁‖ ≠ ‖ρ₂‖` and `x` is
not eventually zero, then `x n ≠ 0` for large `n` and `x (n + 1) / x n` tends to `ρ₁` or to `ρ₂`.

## Main results

* `TauCeti.eventually_ne_zero_of_difference_eq_zero`: such a solution has no zeros for large `n`.
* `TauCeti.tendsto_succ_div_of_difference_eq_zero`: the limit of the ratios is `ρ₁` or `ρ₂`.

## References

* O. Perron, *Über einen Satz des Herrn Poincaré*, J. Reine Angew. Math. 136 (1909), 17–37.
* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  Appendix B, pp. 76–80.

The statement and the splitting of a solution into its two characteristic components are adapted
from `DLMFMathlib/Analysis/SpecificLimits/PoincarePerron.lean`
(`exists_ratio_limit_of_recurrence`) in B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Filter Topology

namespace TauCeti

/-! ### Two nonnegative sequences with different growth rates -/

section Real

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

/-- For `r < 0`, `u / v → 0`: since `0 ≤ u (n + 1)`, the bound for `u (n + 1)` gives
`u n ≤ (ε / 2) v n` for large `n`. -/
private theorem tendsto_div_zero_of_neg (hr : r < 0) (hu : ∀ n, 0 ≤ u n)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, u (n + 1) ≤ r * u n + δ * (u n + v n)) :
    Tendsto (fun n => u n / v n) atTop (𝓝 0) := by
  -- with `δ = -r / 2`, `0 ≤ u (n + 1)` gives `u n ≤ v n`
  have hv : ∀ᶠ n in atTop, 0 ≤ v n :=
    (h (-r / 2) (by linarith)).mono fun n hn => by nlinarith [hu n, hu (n + 1)]
  refine tendsto_order.2 ⟨fun a ha => hv.mono fun n hn => ha.trans_le (div_nonneg (hu n) hn),
    fun ε hε => ?_⟩
  filter_upwards [h (-r * ε / (2 + ε)) (by have := neg_pos.2 hr; positivity), hv] with n hn hvn
  have hδ : -r * ε / (2 + ε) * (2 + ε) = -r * ε := by field_simp
  have h2u : 0 ≤ r * (2 * u n - ε * v n) := by
    rw [show r * (2 * u n - ε * v n) =
      (2 + ε) * (r * u n + -r * ε / (2 + ε) * (u n + v n)) by
        linear_combination -(u n + v n) * hδ]
    exact mul_nonneg (by positivity) ((hu (n + 1)).trans hn)
  rcases hvn.eq_or_lt with h0 | h0
  · rwa [← h0, div_zero]
  rw [div_lt_iff₀ h0]
  nlinarith [nonpos_of_mul_nonneg_right h2u hr]

/-- If `u ≤ K v` for large `n`, then `u / v → 0`. -/
private theorem tendsto_div_zero_of_eventually_le (hrs : r < s) (hu : ∀ n, 0 ≤ u n)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, u (n + 1) ≤ r * u n + δ * (u n + v n) ∧
      s * v n - δ * (u n + v n) ≤ v (n + 1)) {K : ℝ} (hK : 0 < K)
    (hc : ∀ᶠ n in atTop, u n ≤ K * v n) : Tendsto (fun n => u n / v n) atTop (𝓝 0) := by
  have hv : ∀ᶠ n in atTop, 0 ≤ v n :=
    hc.mono fun n hn => nonneg_of_mul_nonneg_right ((hu n).trans hn) hK
  have hw : ∀ᶠ n in atTop, 0 ≤ u n / v n := hv.mono fun n hn => div_nonneg (hu n) hn
  have hwK : ∀ᶠ n in atTop, u n / v n ≤ K := by
    filter_upwards [hc, hv] with n hn hvn using div_le_of_le_mul₀ hvn hK.le (by linarith)
  rcases lt_or_ge r 0 with hr | hr
  · exact tendsto_div_zero_of_neg hr hu fun δ hδ => (h δ hδ).mono fun _ hn => hn.1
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

/-- One of `u` and `v` is negligible with respect to the other. -/
private theorem tendsto_div_zero_or (hrs : r < s) (hu : ∀ n, 0 ≤ u n)
    (hv : ∀ n, 0 ≤ v n) (huv : ∀ᶠ n in atTop, 0 < u n + v n)
    (h : ∀ δ > 0, ∀ᶠ n in atTop, u (n + 1) ≤ r * u n + δ * (u n + v n) ∧
      s * v n - δ * (u n + v n) ≤ v (n + 1)) :
    ((∀ᶠ n in atTop, 0 < v n) ∧ Tendsto (fun n => u n / v n) atTop (𝓝 0)) ∨
      (∀ᶠ n in atTop, 0 < u n) ∧ Tendsto (fun n => v n / u n) atTop (𝓝 0) := by
  by_cases hK : ∃ K > 0, ∃ᶠ n in atTop, u n ≤ K * v n
  · obtain ⟨K, hK, hf⟩ := hK
    have hc : ∀ᶠ n in atTop, u n ≤ K * v n := by
      rcases lt_or_ge r 0 with hr | hr
      · -- for `r < 0`, `0 ≤ u (n + 1)` gives `u ≤ v` for large `n`
        refine (h (-r * K / (1 + K)) (by have := neg_pos.2 hr; positivity)).mono fun n hn => ?_
        have hδ : -r * K / (1 + K) * (1 + K) = -r * K := by field_simp
        have h0 : 0 ≤ r * (u n - K * v n) := by
          rw [show r * (u n - K * v n) = (1 + K) * (r * u n + -r * K / (1 + K) * (u n + v n)) by
            linear_combination -(u n + v n) * hδ]
          exact mul_nonneg (by positivity) ((hu (n + 1)).trans hn.1)
        nlinarith [nonpos_of_mul_nonneg_right h0 hr]
      obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_le_mul_succ hrs hr h hK)
      obtain ⟨m, hm, hum⟩ := frequently_atTop.1 hf N
      exact eventually_atTop.2 ⟨m, fun n hn =>
        Nat.le_induction hum (fun k hk ih => hN k (hm.trans hk) ih) n hn⟩
    have hv' : ∀ᶠ n in atTop, 0 < v n := by
      filter_upwards [hc, huv] with n hn hn'
      refine (hv n).lt_of_ne fun h0 => ?_
      rw [← h0] at hn hn'
      linarith
    exact .inl ⟨hv', tendsto_div_zero_of_eventually_le hrs hu h hK hc⟩
  · push Not at hK
    have hu' : ∀ᶠ n in atTop, 0 < u n :=
      (hK 1 one_pos).mono fun n hn => (mul_nonneg one_pos.le (hv n)).trans_lt hn
    refine .inr ⟨hu', tendsto_order.2 ⟨fun a ha => .of_forall fun n =>
      ha.trans_le (div_nonneg (hv n) (hu n)), fun ε hε => ?_⟩⟩
    filter_upwards [hK ε⁻¹ (inv_pos.2 hε), hu'] with n hn hn'
    rwa [div_lt_iff₀ hn', ← inv_mul_lt_iff₀ hε]

end Real

/-! ### The two characteristic components of a solution -/

variable {𝕜 : Type*} [NormedField 𝕜] {x f g : ℕ → 𝕜} {ρ₁ ρ₂ : 𝕜}

/-- If `x' - σ x` is negligible with respect to `x' - ρ x`, then `x' / x → σ`. -/
private theorem eventually_ne_zero_and_tendsto_div {x' : ℕ → 𝕜} {ρ σ : 𝕜}
    (hz : ∀ᶠ n in atTop, x' n - ρ * x n ≠ 0)
    (h : Tendsto (fun n => (x' n - σ * x n) / (x' n - ρ * x n)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, x n ≠ 0) ∧ Tendsto (fun n => x' n / x n) atTop (𝓝 σ) := by
  have hx : ∀ᶠ n in atTop, x n ≠ 0 := by
    filter_upwards [hz, h.eventually_ne zero_ne_one] with n hzn hn h0
    rw [h0, mul_zero, mul_zero, sub_zero] at hn
    rw [h0, mul_zero, sub_zero] at hzn
    exact hn (div_self hzn)
  -- for `ρ = σ` the quotients would be `1`
  have hρσ : ρ ≠ σ := by
    rintro rfl
    obtain ⟨n, hzn, hn⟩ := (hz.and (h.eventually_ne zero_ne_one)).exists
    exact hn (div_self hzn)
  refine ⟨hx, ?_⟩
  have hlim := ((h.const_mul (σ - ρ)).div (tendsto_const_nhds.sub h)
    (by simp : (1 : 𝕜) - 0 ≠ 0)).const_add σ
  simp only [mul_zero, zero_div, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hx, hz] with n hn hzn
  have hd : x' n - ρ * x n - (x' n - σ * x n) = (σ - ρ) * x n := by ring
  have hσ : σ - ρ ≠ 0 := sub_ne_zero.2 hρσ.symm
  simp only [Pi.div_apply]
  rw [one_sub_div hzn, hd]
  field_simp
  ring

/-- The components `x (n + 1) - ρ₂ x n` and `x (n + 1) - ρ₁ x n` are multiplied in one step by
`ρ₁` and `ρ₂`, up to an error which is small with respect to both. -/
private theorem eventually_norm_component_bounds (hρ : ρ₁ ≠ ρ₂)
    (hf : Tendsto f atTop (𝓝 (-(ρ₁ + ρ₂)))) (hg : Tendsto g atTop (𝓝 (ρ₁ * ρ₂)))
    (hx : ∀ᶠ n in atTop, x (n + 2) + f n * x (n + 1) + g n * x n = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      ‖x (n + 1 + 1) - ρ₂ * x (n + 1)‖ ≤ ‖ρ₁‖ * ‖x (n + 1) - ρ₂ * x n‖ +
        δ * (‖x (n + 1) - ρ₂ * x n‖ + ‖x (n + 1) - ρ₁ * x n‖) ∧
      ‖ρ₂‖ * ‖x (n + 1) - ρ₁ * x n‖ -
        δ * (‖x (n + 1) - ρ₂ * x n‖ + ‖x (n + 1) - ρ₁ * x n‖) ≤
          ‖x (n + 1 + 1) - ρ₁ * x (n + 1)‖ := by
  have hD : ρ₂ - ρ₁ ≠ 0 := sub_ne_zero.2 hρ.symm
  -- The error is `p (x (n + 1) - ρ₂ x n) - q (x (n + 1) - ρ₁ x n)` with `p → 0` and `q → 0`.
  have hlim (ρ : 𝕜) : Tendsto
      (fun n => ((f n + (ρ₁ + ρ₂)) * ρ + (g n - ρ₁ * ρ₂)) / (ρ₂ - ρ₁)) atTop (𝓝 0) := by
    have := (((hf.add_const (ρ₁ + ρ₂)).mul_const ρ).add (hg.sub_const (ρ₁ * ρ₂))).div_const
      (ρ₂ - ρ₁)
    simpa using this
  filter_upwards [hx, (hlim ρ₁).norm.eventually_le_const (by simpa using hδ),
    (hlim ρ₂).norm.eventually_le_const (by simpa using hδ)] with n hn hp hq
  set p := ((f n + (ρ₁ + ρ₂)) * ρ₁ + (g n - ρ₁ * ρ₂)) / (ρ₂ - ρ₁) with hpdef
  set q := ((f n + (ρ₁ + ρ₂)) * ρ₂ + (g n - ρ₁ * ρ₂)) / (ρ₂ - ρ₁) with hqdef
  set y := x (n + 1) - ρ₂ * x n with hy
  set z := x (n + 1) - ρ₁ * x n with hz
  have he : p * y - q * z = -(f n + (ρ₁ + ρ₂)) * x (n + 1) - (g n - ρ₁ * ρ₂) * x n := by
    rw [hpdef, hqdef, hy, hz]
    field_simp
    ring
  have hle : ‖p * y - q * z‖ ≤ δ * (‖y‖ + ‖z‖) := by
    calc ‖p * y - q * z‖ ≤ ‖p‖ * ‖y‖ + ‖q‖ * ‖z‖ := by
          simpa only [norm_mul] using norm_sub_le (p * y) (q * z)
      _ ≤ δ * ‖y‖ + δ * ‖z‖ := by gcongr
      _ = δ * (‖y‖ + ‖z‖) := by ring
  have h₁ : x (n + 1 + 1) - ρ₂ * x (n + 1) = ρ₁ * y + (p * y - q * z) := by
    rw [he, hy]; linear_combination hn
  have h₂ : x (n + 1 + 1) - ρ₁ * x (n + 1) = ρ₂ * z + (p * y - q * z) := by
    rw [he, hz]; linear_combination hn
  rw [h₁, h₂, ← norm_mul, ← norm_mul]
  exact ⟨(norm_add_le _ _).trans (by gcongr),
    (sub_le_sub_left hle _).trans (norm_sub_le_norm_add _ _)⟩

/-- The two theorems below for `‖ρ₁‖ < ‖ρ₂‖`. -/
private theorem eventually_ne_zero_and_tendsto_succ_div (hρ : ‖ρ₁‖ < ‖ρ₂‖)
    (hf : Tendsto f atTop (𝓝 (-(ρ₁ + ρ₂)))) (hg : Tendsto g atTop (𝓝 (ρ₁ * ρ₂)))
    (hx : ∀ᶠ n in atTop, x (n + 2) + f n * x (n + 1) + g n * x n = 0)
    (hne : ∃ᶠ n in atTop, x n ≠ 0) :
    (∀ᶠ n in atTop, x n ≠ 0) ∧ (Tendsto (fun n => x (n + 1) / x n) atTop (𝓝 ρ₁) ∨
      Tendsto (fun n => x (n + 1) / x n) atTop (𝓝 ρ₂)) := by
  have hρ' : ρ₁ ≠ ρ₂ := fun h => hρ.ne (congrArg norm h)
  have hpos : ∀ᶠ n in atTop, 0 < ‖x (n + 1) - ρ₂ * x n‖ + ‖x (n + 1) - ρ₁ * x n‖ := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx
    filter_upwards [eventually_ge_atTop N] with m hm
    by_contra! h
    have h₂ : x (m + 1) - ρ₂ * x m = 0 :=
      norm_le_zero_iff.1 ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
    have h₁ : x (m + 1) - ρ₁ * x m = 0 :=
      norm_le_zero_iff.1 ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
    -- Two consecutive zeros make the solution vanish from there on.
    have h0 : x m = 0 := (mul_eq_zero.1 (by linear_combination h₁ - h₂ :
      (ρ₂ - ρ₁) * x m = 0)).resolve_left (sub_ne_zero.2 hρ'.symm)
    have hall (n : ℕ) (hn : m ≤ n) : x n = 0 ∧ x (n + 1) = 0 := by
      induction n, hn using Nat.le_induction with
      | base => exact ⟨h0, by simpa [h0] using h₁⟩
      | succ k hk ih => exact ⟨ih.2, by simpa [ih.1, ih.2] using hN k (hm.trans hk)⟩
    obtain ⟨n, hn, hxn⟩ := frequently_atTop.1 hne m
    exact hxn (hall n hn).1
  rcases tendsto_div_zero_or (u := fun n => ‖x (n + 1) - ρ₂ * x n‖)
    (v := fun n => ‖x (n + 1) - ρ₁ * x n‖) hρ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    hpos
    (fun δ hδ => eventually_norm_component_bounds hρ' hf hg hx hδ) with ⟨hz, h⟩ | ⟨hz, h⟩
  · have := eventually_ne_zero_and_tendsto_div (hz.mono fun _ => norm_pos_iff.1)
      (tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [norm_div] using h))
    exact ⟨this.1, .inr this.2⟩
  · have := eventually_ne_zero_and_tendsto_div (hz.mono fun _ => norm_pos_iff.1)
      (tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [norm_div] using h))
    exact ⟨this.1, .inl this.2⟩

/-- A solution, for large `n`, of `x (n + 2) + f n * x (n + 1) + g n * x n = 0` with
`f n → -(ρ₁ + ρ₂)`, `g n → ρ₁ ρ₂` and `‖ρ₁‖ ≠ ‖ρ₂‖` that has nonzero terms of arbitrarily large
index has only nonzero terms from some index on. -/
theorem eventually_ne_zero_of_difference_eq_zero (hρ : ‖ρ₁‖ ≠ ‖ρ₂‖)
    (hf : Tendsto f atTop (𝓝 (-(ρ₁ + ρ₂)))) (hg : Tendsto g atTop (𝓝 (ρ₁ * ρ₂)))
    (hx : ∀ᶠ n in atTop, x (n + 2) + f n * x (n + 1) + g n * x n = 0)
    (hne : ∃ᶠ n in atTop, x n ≠ 0) : ∀ᶠ n in atTop, x n ≠ 0 := by
  rcases hρ.lt_or_gt with h | h
  · exact (eventually_ne_zero_and_tendsto_succ_div h hf hg hx hne).1
  · rw [add_comm] at hf
    rw [mul_comm] at hg
    exact (eventually_ne_zero_and_tendsto_succ_div h hf hg hx hne).1

/-- **The Poincaré–Perron theorem** for second-order recurrences. Let `x` satisfy, for large `n`,
`x (n + 2) + f n * x (n + 1) + g n * x n = 0` with `f n → -(ρ₁ + ρ₂)`, `g n → ρ₁ ρ₂` and
`‖ρ₁‖ ≠ ‖ρ₂‖`. If `x` is not eventually zero, then `x (n + 1) / x n` tends to `ρ₁` or to `ρ₂`. -/
theorem tendsto_succ_div_of_difference_eq_zero (hρ : ‖ρ₁‖ ≠ ‖ρ₂‖)
    (hf : Tendsto f atTop (𝓝 (-(ρ₁ + ρ₂)))) (hg : Tendsto g atTop (𝓝 (ρ₁ * ρ₂)))
    (hx : ∀ᶠ n in atTop, x (n + 2) + f n * x (n + 1) + g n * x n = 0)
    (hne : ∃ᶠ n in atTop, x n ≠ 0) :
    Tendsto (fun n => x (n + 1) / x n) atTop (𝓝 ρ₁) ∨
      Tendsto (fun n => x (n + 1) / x n) atTop (𝓝 ρ₂) := by
  rcases hρ.lt_or_gt with h | h
  · exact (eventually_ne_zero_and_tendsto_succ_div h hf hg hx hne).2
  · rw [add_comm] at hf
    rw [mul_comm] at hg
    exact (eventually_ne_zero_and_tendsto_succ_div h hf hg hx hne).2.symm

end TauCeti
