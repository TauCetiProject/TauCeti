/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.SpecificLimits.Raabe

/-!
# Summable solutions of second-order recurrences

Let `x` be a solution, for large `n`, of the recurrence

`x (n + 2) + f n * x (n + 1) + g n * x n = 0`

where `f n = -(1 + ρ) + φ / n + o(1 / n)` and `g n = ρ + ψ / n + o(1 / n)`, so that the limiting
characteristic polynomial `t² - (1 + ρ) t + ρ` has the roots `1` and `ρ`. If `‖ρ‖ < 1`, solutions
belonging to the root `1` behave like powers `n ^ (-(φ + ψ) / (1 - ρ))` up to factors of smaller
order. Accordingly every solution is absolutely summable when the real part of
`(φ + ψ) / (1 - ρ)` exceeds `1`.

## Main results

* `TauCeti.summable_norm_of_recurrence`: this criterion for absolute summability.

## References

* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, Theorem 8.1, p. 145
  (the case of the coefficients of the local Heun function).
-/

public section

open Filter Topology

namespace TauCeti

/-- Two nonnegative sequences, the first of which is multiplied in one step by at most
`1 - s / n` with `s > 1` and the second by at most a constant `q < 1`, up to mutual errors of
order `1 / n`, have a summable sum. -/
private theorem summable_add_of_coupled_le {u v : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n)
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
  refine .of_nonneg_of_le (fun n ↦ add_nonneg (hu n) (hv n)) (fun n ↦ ?_)
    (hsum.mul_left (1 + K⁻¹))
  rw [Real.norm_of_nonneg (hw n)]
  have h : (1 + K⁻¹) * (u n + K * v n) = u n + v n + (K⁻¹ * u n + K * v n) := by
    field_simp
    ring
  rw [h]
  exact le_add_of_nonneg_right
    (add_nonneg (mul_nonneg (inv_nonneg.2 hK.le) (hu n)) (mul_nonneg hK.le (hv n)))

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Solutions of the first-order system `y' = (1 + H) y + G z`, `z' = H y + (ρ + G) z` with
`‖ρ‖ < 1` are absolutely summable if `n * H n` tends to a limit of real part below `-1` and
`n * G n` converges. -/
private theorem summable_norm_add_norm_of_coupled {y z H G : ℕ → 𝕜} {ρ c d : 𝕜} (hρ : ‖ρ‖ < 1)
    (hH : Tendsto (fun n : ℕ ↦ (n : 𝕜) * H n) atTop (𝓝 c))
    (hG : Tendsto (fun n : ℕ ↦ (n : 𝕜) * G n) atTop (𝓝 d)) (hc : RCLike.re c < -1)
    (hy : ∀ᶠ n in atTop, y (n + 1) = (1 + H n) * y n + G n * z n)
    (hz : ∀ᶠ n in atTop, z (n + 1) = H n * y n + (ρ + G n) * z n) :
    Summable fun n ↦ ‖y n‖ + ‖z n‖ := by
  obtain ⟨r, hcr, hr⟩ := exists_between hc
  let M := max ‖c‖ ‖d‖ + 1
  have hbound {w : ℕ → 𝕜} {b : 𝕜} (hw : Tendsto (fun n : ℕ ↦ (n : 𝕜) * w n) atTop (𝓝 b))
      (hb : ‖b‖ < M) : ∀ᶠ n : ℕ in atTop, ‖w n‖ ≤ M / n := by
    filter_upwards [hw.norm.eventually_le_const hb, eventually_gt_atTop 0] with n hn hn0
    rwa [norm_mul, RCLike.norm_natCast, mul_comm, ← le_div_iff₀ (Nat.cast_pos.2 hn0)] at hn
  have hHb := hbound hH ((le_max_left _ _).trans_lt (lt_add_one _))
  have hGb := hbound hG ((le_max_right _ _).trans_lt (lt_add_one _))
  refine summable_add_of_coupled_le (s := -r) (M := M) (fun n ↦ norm_nonneg (y n))
    (fun n ↦ norm_nonneg (z n)) (by linarith) hρ ?_ ?_
  · filter_upwards [hy, eventually_norm_one_add_le_of_tendsto_natCast_mul hH hcr, hGb]
      with n hn h₁ h₂
    rw [hn, neg_div, sub_neg_eq_add]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
  · filter_upwards [hz, hHb, hGb] with n hn h₁ h₂
    rw [hn]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    gcongr
    exact (norm_add_le _ _).trans (by gcongr)

/-- **Absolutely summable solutions of a second-order recurrence.** Suppose that, for large `n`,
`x (n + 2) + f n * x (n + 1) + g n * x n = 0`, where `n * (f n + (1 + ρ))` tends to `φ` and
`n * (g n - ρ)` tends to `ψ`, with `‖ρ‖ < 1`. If the real part of `(φ + ψ) / (1 - ρ)` is larger
than `1`, then `∑ ‖x n‖` converges. -/
theorem summable_norm_of_recurrence {x f g : ℕ → 𝕜} {ρ φ ψ : 𝕜} (hρ : ‖ρ‖ < 1)
    (hf : Tendsto (fun n : ℕ ↦ (n : 𝕜) * (f n + (1 + ρ))) atTop (𝓝 φ))
    (hg : Tendsto (fun n : ℕ ↦ (n : 𝕜) * (g n - ρ)) atTop (𝓝 ψ))
    (hx : ∀ᶠ n in atTop, x (n + 2) + f n * x (n + 1) + g n * x n = 0)
    (hre : 1 < RCLike.re ((φ + ψ) / (1 - ρ))) :
    Summable fun n ↦ ‖x n‖ := by
  have hD : 1 - ρ ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [← h] at hρ
  -- Pass to the components of `x` along the two characteristic roots.
  let y : ℕ → 𝕜 := fun n ↦ x (n + 1) - ρ * x n
  let z : ℕ → 𝕜 := fun n ↦ x (n + 1) - x n
  let H : ℕ → 𝕜 := fun n ↦ -((f n + (1 + ρ)) + (g n - ρ)) / (1 - ρ)
  let G : ℕ → 𝕜 := fun n ↦ (ρ * (f n + (1 + ρ)) + (g n - ρ)) / (1 - ρ)
  have hH : Tendsto (fun n : ℕ ↦ (n : 𝕜) * H n) atTop (𝓝 (-((φ + ψ) / (1 - ρ)))) := by
    rw [← neg_div]
    exact ((hf.add hg).neg.div_const (1 - ρ)).congr fun n ↦ by simp only [H]; ring
  have hG : Tendsto (fun n : ℕ ↦ (n : 𝕜) * G n) atTop (𝓝 ((ρ * φ + ψ) / (1 - ρ))) :=
    (((hf.const_mul ρ).add hg).div_const (1 - ρ)).congr fun n ↦ by simp only [G]; ring
  have hsum : Summable fun n ↦ ‖y n‖ + ‖z n‖ := by
    refine summable_norm_add_norm_of_coupled hρ hH hG (by rw [map_neg]; exact neg_lt_neg hre)
      ?_ ?_
    all_goals
      filter_upwards [hx] with n hn
      have hHn : (1 - ρ) * H n = -((f n + (1 + ρ)) + (g n - ρ)) := mul_div_cancel₀ _ hD
      have hGn : (1 - ρ) * G n = ρ * (f n + (1 + ρ)) + (g n - ρ) := mul_div_cancel₀ _ hD
      refine mul_left_cancel₀ hD ?_
      simp only [y, z]
      linear_combination (1 - ρ) * hn - (x (n + 1) - ρ * x n) * hHn - (x (n + 1) - x n) * hGn
  refine .of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_) (hsum.mul_left ‖1 - ρ‖⁻¹)
  have hxn : x n = (1 - ρ)⁻¹ * (y n - z n) := by
    simp only [y, z]
    field_simp
    ring
  rw [hxn, norm_mul, norm_inv]
  gcongr
  exact norm_sub_le _ _

end TauCeti
