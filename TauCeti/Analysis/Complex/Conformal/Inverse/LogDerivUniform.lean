/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ValueDistribution.Disc.Characteristic
public import TauCeti.Analysis.Complex.ValueDistribution.Proximity.LogDeriv

/-!
# Uniform logarithmic-derivative estimates for omitted values and `g / g'`

This file uniformizes main's omitted-value and `g / g'` logarithmic-derivative estimates at the
transfer radii `ρ = max r (1/4)` and `R = (1 + r)/2` for `0 < r < 1`.

* `TauCeti.proximity_logDeriv_const_sub_le_uniform`: if `g` is analytic and omits `w` on
  `closedBall 0 R` with `‖w - g 0‖ = 1`, then
  `m(r, logDeriv (w - g)) ≤ log⁺ (16 * (m(R, g) + log⁺ ‖w‖ + log 2) / (1 - r)) + exp (-1)`.
* `TauCeti.proximity_div_deriv_le_uniform`: under the same hypotheses and `deriv g 0 ≠ 0`,
  `m(r, g / g') ≤ m(R, g) + log⁺ (16 * (m(R, g) + log⁺ ‖w‖ + log 2) / (1 - r)) + exp (-1)
    + log⁺ ‖w‖ + log 2 - log ‖g' 0‖`.

The proof transfers the radius in main's bounds via `AnalyticOnNhd.proximity_top_mono` and removes
the `1/(R - ρ)` factor using `R - ρ ≥ (1 - r)/4`. The transfer radii are inline (the same radii are
`transferRadius` and `outerRadius` in `Transfer.lean`) and all helpers are private.

## Main results

* `TauCeti.proximity_logDeriv_const_sub_le_uniform`
* `TauCeti.proximity_div_deriv_le_uniform`
-/

public section

noncomputable section

open Complex Filter Metric Real Set Topology ValueDistribution
open scoped Topology

namespace TauCeti

/-- The transfer radius `max r (1/4)`. -/
private def uniformRho (r : ℝ) : ℝ :=
  max r (1 / 4)

/-- The outer radius `(1 + r)/2`. -/
private def uniformOuter (r : ℝ) : ℝ :=
  (1 + r) / 2

private lemma uniformRho_lt_outer {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    uniformRho r < uniformOuter r := by
  rw [uniformRho, uniformOuter]
  rcases le_total r (1 / 4) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

private lemma outer_sub_uniformRho_ge {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - r) / 4 ≤ uniformOuter r - uniformRho r := by
  rw [uniformRho, uniformOuter]
  rcases le_total r (1 / 4) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

private lemma uniformRho_pos (r : ℝ) : 0 < uniformRho r :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

/-- The arithmetic step removing the `1/(R - ρ)` factor in favour of `1/(1 - r)`. -/
private lemma uniform_ratio_le {r R ρ A : ℝ} (hr1 : r < 1) (hρR : ρ < R)
    (hgap : (1 - r) / 4 ≤ R - ρ) (hA : 0 ≤ A) :
    4 * A / (R - ρ) ≤ 16 * A / (1 - r) := by
  have hRgap : 0 < R - ρ := by linarith
  have h1 : 1 / (R - ρ) ≤ 4 / (1 - r) := by
    rw [div_le_div_iff₀ hRgap (by linarith)]
    nlinarith
  calc 4 * A / (R - ρ) = 4 * A * (1 / (R - ρ)) := by field_simp
    _ ≤ 4 * A * (4 / (1 - r)) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 16 * A / (1 - r) := by
        field_simp
        ring

/-- The `logDeriv` of `w - g` is analytic where `g` is analytic and omits `w`. -/
private lemma analyticOnNhd_logDeriv_const_sub {g : ℂ → ℂ} {w : ℂ} {R : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (hw : ∀ z ∈ closedBall 0 R, g z ≠ w) :
    AnalyticOnNhd ℂ (logDeriv fun z => w - g z) (closedBall 0 R) := by
  have hsub : AnalyticOnNhd ℂ (fun z => w - g z) (closedBall 0 R) :=
    analyticOnNhd_const.fun_sub hg
  have hzero : ∀ z ∈ closedBall 0 R, (fun z => w - g z) z ≠ 0 := by
    intro z hz hzero
    exact hw z hz (sub_eq_zero.mp hzero).symm
  change AnalyticOnNhd ℂ (fun x => deriv (fun z => w - g z) x / (w - g x)) _
  exact hsub.deriv.div hsub hzero

/-- **Uniform omitted-value logarithmic-derivative estimate.** If `g` is analytic on
`closedBall 0 R` (`R = (1 + r)/2`) and omits `w` there, with `‖w - g 0‖ = 1` and `0 < r < 1`,
then `m(r, logDeriv (w - g)) ≤ log⁺ (16 * (m(R, g) + log⁺ ‖w‖ + log 2) / (1 - r)) + exp (-1)`. -/
theorem proximity_logDeriv_const_sub_le_uniform {g : ℂ → ℂ} {r : ℝ} {w : ℂ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 ((1 + r) / 2)))
    (hw : ∀ z ∈ closedBall 0 ((1 + r) / 2), g z ≠ w) (h0 : ‖w - g 0‖ = 1) :
    ValueDistribution.proximity (logDeriv fun z => w - g z) ⊤ r ≤
      log⁺ (16 * (ValueDistribution.proximity g ⊤ ((1 + r) / 2) + log⁺ ‖w‖ + Real.log 2) /
          (1 - r)) + Real.exp (-1) := by
  set R : ℝ := (1 + r) / 2 with hR_def
  set ρ : ℝ := max r (1 / 4) with hρ_def
  have hρpos : 0 < ρ := uniformRho_pos r
  have hρR : ρ < R := by
    rw [hρ_def, hR_def]
    exact (by simpa [uniformRho, uniformOuter] using uniformRho_lt_outer hr0 hr1)
  have hgap : (1 - r) / 4 ≤ R - ρ := by
    rw [hρ_def, hR_def]
    exact (by simpa [uniformRho, uniformOuter] using outer_sub_uniformRho_ge hr0 hr1)
  have hs : AnalyticOnNhd ℂ (logDeriv fun z => w - g z) (closedBall 0 R) :=
    analyticOnNhd_logDeriv_const_sub hg hw
  have hsρ : AnalyticOnNhd ℂ (logDeriv fun z => w - g z) (closedBall 0 ρ) :=
    hs.mono (closedBall_subset_closedBall hρR.le)
  have hmono : ValueDistribution.proximity (logDeriv fun z => w - g z) ⊤ r ≤
      ValueDistribution.proximity (logDeriv fun z => w - g z) ⊤ ρ :=
    AnalyticOnNhd.proximity_top_mono (g := logDeriv fun z => w - g z) hsρ hr0.le
      (by simp [hρ_def])
  have hmain := AnalyticOnNhd.proximity_logDeriv_const_sub_top_le (g := g) (w := w) (R := R)
    (r := ρ) hg hw h0 (by rwa [abs_of_pos hρpos])
  have hA : 0 ≤ ValueDistribution.proximity g ⊤ R + log⁺ ‖w‖ + Real.log 2 := by
    exact add_nonneg (add_nonneg (ValueDistribution.proximity_nonneg R) posLog_nonneg)
      (Real.log_nonneg (by norm_num))
  have hratio := uniform_ratio_le hr1 hρR hgap hA
  have hnonneg_ratio : 0 ≤ 4 * (ValueDistribution.proximity g ⊤ R + log⁺ ‖w‖ + Real.log 2) /
      (R - ρ) := div_nonneg (mul_nonneg (by norm_num) hA) (sub_pos.mpr hρR).le
  have hlog := posLog_le_posLog (by linarith) hratio
  have hmain' : ValueDistribution.proximity (logDeriv fun z => w - g z) ⊤ ρ ≤
      log⁺ (4 * (ValueDistribution.proximity g ⊤ R + log⁺ ‖w‖ + Real.log 2) / (R - ρ)) +
        Real.exp (-1) := by
    simpa [abs_of_pos hρpos] using hmain
  refine hmono.trans ?_
  calc ValueDistribution.proximity (logDeriv fun z => w - g z) ⊤ ρ
      ≤ log⁺ (4 * (ValueDistribution.proximity g ⊤ R + log⁺ ‖w‖ + Real.log 2) / (R - ρ)) +
          Real.exp (-1) := by
        exact hmain'
    _ ≤ log⁺ (16 * (ValueDistribution.proximity g ⊤ R + log⁺ ‖w‖ + Real.log 2) / (1 - r)) +
          Real.exp (-1) := by
        linarith [hlog]

/-- **Uniform estimate for `g / g'`.** Under the hypotheses of
`proximity_logDeriv_const_sub_le_uniform` and `deriv g 0 ≠ 0`,
`m(r, g / g') ≤ m(R, g) + log⁺ (16 * (m(R, g) + log⁺ ‖w‖ + log 2) / (1 - r)) + exp (-1)
  + log⁺ ‖w‖ + log 2 - log ‖g' 0‖`. -/
theorem proximity_div_deriv_le_uniform {g : ℂ → ℂ} {r : ℝ} {w : ℂ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 ((1 + r) / 2)))
    (hw : ∀ z ∈ closedBall 0 ((1 + r) / 2), g z ≠ w) (h0 : ‖w - g 0‖ = 1)
    (hderiv : deriv g 0 ≠ 0) :
    ValueDistribution.proximity (g / deriv g) ⊤ r ≤
      ValueDistribution.proximity g ⊤ ((1 + r) / 2) +
        log⁺ (16 * (ValueDistribution.proximity g ⊤ ((1 + r) / 2) + log⁺ ‖w‖ + Real.log 2) /
          (1 - r)) + Real.exp (-1) + log⁺ ‖w‖ + Real.log 2 - Real.log ‖deriv g 0‖ := by
  set R : ℝ := (1 + r) / 2 with hR_def
  have hRr : r < R := by rw [hR_def]; linarith
  have hg_r : AnalyticOnNhd ℂ g (closedBall 0 |r|) := by
    rw [abs_of_pos hr0]
    exact hg.mono (closedBall_subset_closedBall hRr.le)
  have hdiv := AnalyticOnNhd.proximity_div_deriv_top_le (g := g) (r := r) hg_r hr0.ne' hderiv w
  have hmg : ValueDistribution.proximity g ⊤ r ≤ ValueDistribution.proximity g ⊤ R :=
    AnalyticOnNhd.proximity_top_mono (g := g) hg hr0.le hRr.le
  have hlog := proximity_logDeriv_const_sub_le_uniform (g := g) (r := r) (w := w)
    hr0 hr1 hg hw h0
  calc ValueDistribution.proximity (g / deriv g) ⊤ r
      ≤ ValueDistribution.proximity g ⊤ r +
          ValueDistribution.proximity (logDeriv fun z => w - g z) ⊤ r +
          log⁺ ‖w‖ + Real.log 2 - Real.log ‖deriv g 0‖ := hdiv
    _ ≤ ValueDistribution.proximity g ⊤ R +
          (log⁺ (16 * (ValueDistribution.proximity g ⊤ R + log⁺ ‖w‖ + Real.log 2) / (1 - r)) +
            Real.exp (-1)) + log⁺ ‖w‖ + Real.log 2 - Real.log ‖deriv g 0‖ := by
        linarith
    _ = ValueDistribution.proximity g ⊤ ((1 + r) / 2) +
          log⁺ (16 * (ValueDistribution.proximity g ⊤ ((1 + r) / 2) + log⁺ ‖w‖ + Real.log 2) /
            (1 - r)) + Real.exp (-1) + log⁺ ‖w‖ + Real.log 2 - Real.log ‖deriv g 0‖ := by
        rw [hR_def]
        ring

end TauCeti
