/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Group.Real
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Real power series: strict bounds persist

For a real power series `∑ aₙ xⁿ` converging at `r₁`, the sum is continuous on `(-r₁, r₁)`.
This file records the consequence that a strict upper bound on the sum at a point `ρ` with
`|ρ| < r₁` persists at some point slightly beyond `ρ`.

## Main results

* `TauCeti.exists_gt_tsum_mul_pow_lt_of_summable`: a bound on the sum at `ρ` persists slightly
  beyond `ρ`.
-/

public section

namespace TauCeti

/-- If `∑ aₙ xⁿ` converges at `r₁` and its sum at some `ρ` with `|ρ| < r₁` is below `B`, then it
converges at some `r' > ρ` with sum below `B`. -/
theorem exists_gt_tsum_mul_pow_lt_of_summable {a : ℕ → ℝ} {ρ r₁ B : ℝ} (hρr₁ : |ρ| < r₁)
    (hs₁ : Summable fun n ↦ a n * r₁ ^ n) (hρB : ∑' n, a n * ρ ^ n < B) :
    ∃ r', ρ < r' ∧ Summable (fun n ↦ a n * r' ^ n) ∧ ∑' n, a n * r' ^ n < B := by
  have hr₁0 : 0 < r₁ := (abs_nonneg ρ).trans_lt hρr₁
  have hrad : ENNReal.ofReal r₁ ≤ (FormalMultilinearSeries.ofScalars ℝ a).radius := by
    rw [← Real.eNorm_of_nonneg hr₁0.le]
    exact FormalMultilinearSeries.le_radius_ofScalars_of_summable_at hs₁
  have hmem : ∀ x : ℝ, |x| < r₁ → x ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal r₁) := fun x hx ↦ by
    rwa [mem_eball_zero_iff, eNorm_lt_ofReal_iff, Real.norm_eq_abs]
  have hcont : ContinuousAt (fun x : ℝ ↦ ∑' n, a n * x ^ n) ρ :=
    (hasFPowerSeriesOnBall_tsum_mul_pow a (ENNReal.ofReal_pos.2 hr₁0) hrad).continuousOn
      |>.continuousAt (Metric.isOpen_eball.mem_nhds (hmem ρ hρr₁))
  have hρr₁' : ρ < r₁ := (le_abs_self ρ).trans_lt hρr₁
  obtain ⟨u, hρu, hu⟩ := exists_Ico_subset_of_mem_nhds
    ((eventually_lt_nhds hρr₁').and (hcont.eventually (gt_mem_nhds hρB))) ⟨r₁, hρr₁'⟩
  obtain ⟨hr'₁, hr'B⟩ : (ρ + u) / 2 < r₁ ∧ ∑' n, a n * ((ρ + u) / 2) ^ n < B :=
    hu ⟨by linarith, by linarith⟩
  refine ⟨(ρ + u) / 2, by linarith, ?_, hr'B⟩
  have hr' : |(ρ + u) / 2| < r₁ := abs_lt.2 ⟨by linarith [neg_abs_le ρ], hr'₁⟩
  exact (FormalMultilinearSeries.summable_norm_mul_pow_of_lt_radius a
    ((mem_eball_zero_iff.1 (hmem _ hr')).trans_le hrad)).of_norm

end TauCeti
