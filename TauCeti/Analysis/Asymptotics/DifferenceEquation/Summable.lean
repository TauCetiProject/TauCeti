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

The splitting into characteristic components follows
`TauCeti/Analysis/Asymptotics/DifferenceEquation/PoincarePerron.lean`, adapted from
`exists_ratio_limit_of_recurrence` in B. Braams' `lean-DLMF`
(`DLMFMathlib/Analysis/SpecificLimits/PoincarePerron.lean`). Here we apply Raabe's test
to a weighted sum of the component norms to prove absolute summability.

## References

* G. Kristensson, *Second Order Differential Equations*, Springer, 2010, Theorem 8.1, p. 145
  (the case of the coefficients of the local Heun function).
-/

public section

open Filter Topology

namespace TauCeti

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
  · filter_upwards [hy, hH.eventually_norm_one_add_le_of_natCast_mul hcr, hGb]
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
