/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ValueDistribution.Disc.Characteristic
public import TauCeti.Analysis.Complex.ValueDistribution.Proximity.LogDeriv

/-!
# Uniform logarithmic-derivative transfer from small radii

Let `g : ℂ → ℂ` be holomorphic and zero-free on `closedBall 0 R`, where `R = (1 + r)/2` for
`0 < r < 1`, and normalized by `‖g 0‖ = 1`. Put `ρ = max r (1/4)`. Main's zero-free
logarithmic-derivative estimate (`AnalyticOnNhd.proximity_logDeriv_top_le`) at radius `ρ`, together
with radial monotonicity of holomorphic proximity (`DifferentiableOn.proximity_top_mono`), gives

`m(r, g'/g) ≤ log⁺ (m(R, g) / ρ * R / (R - ρ)) + log 2 + exp (-1)`.

Since `ρ ≥ 1/4` and `R - ρ ≥ (1 - r)/4`, the `1/r` factor is uniformly bounded:

`m(r, g'/g) ≤ log⁺ (16 * m(R, g) * R / (1 - r)) + log 2 + exp (-1)`.

This is the logarithmic-derivative transfer step of `ConformalMappingPartII` §9.5. The transfer
radii are written inline (`max r (1/4)`, `(1 + r)/2`); `Transfer.lean` in this package packages
the same radii as `transferRadius` and `outerRadius`.

## Main results

* `TauCeti.proximity_logDeriv_le_transferRadius`: the logarithmic-derivative estimate at
  `ρ = max r (1/4)` and `R = (1 + r)/2`.
* `TauCeti.proximity_logDeriv_le_uniform`: the same estimate with the `1/r` factor replaced by the
  uniform constant `16`.
-/

public section

noncomputable section

open Complex Filter Metric Real Set Topology ValueDistribution
open scoped Topology

namespace TauCeti

/-- The larger logarithmic-derivative radius `max r (1/4)`. -/
private def logDerivRho (r : ℝ) : ℝ :=
  max r (1 / 4)

/-- The intermediate outer radius `(1 + r)/2`. -/
private def logDerivOuter (r : ℝ) : ℝ :=
  (1 + r) / 2

private lemma quarter_le_logDerivRho (r : ℝ) : (1 / 4 : ℝ) ≤ logDerivRho r :=
  le_max_right _ _

private lemma le_logDerivRho (r : ℝ) : r ≤ logDerivRho r :=
  le_max_left _ _

private lemma logDerivRho_lt_outer {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    logDerivRho r < logDerivOuter r := by
  rw [logDerivRho, logDerivOuter]
  rcases le_total r (1 / 4) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

private lemma outer_sub_logDerivRho_ge {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - r) / 4 ≤ logDerivOuter r - logDerivRho r := by
  rw [logDerivRho, logDerivOuter]
  rcases le_total r (1 / 4) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith

/-- **Logarithmic-derivative transfer at `ρ = max r (1/4)`.** For `g` holomorphic and zero-free
on `closedBall 0 ((1 + r)/2)` with `‖g 0‖ = 1` and `0 < r < 1`,
`m(r, g'/g) ≤ log⁺ (m(R, g) / ρ * R / (R - ρ)) + log 2 + exp (-1)` with
`ρ = max r (1/4)` and `R = (1 + r)/2`. -/
theorem proximity_logDeriv_le_transferRadius {g : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 ((1 + r) / 2)))
    (hn : ∀ w ∈ closedBall 0 ((1 + r) / 2), g w ≠ 0) (h0 : ‖g 0‖ = 1) :
    ValueDistribution.proximity (logDeriv g) ⊤ r ≤
      log⁺ (ValueDistribution.proximity g ⊤ ((1 + r) / 2) /
          max r (1 / 4) * ((1 + r) / 2) / (((1 + r) / 2) - max r (1 / 4))) +
        Real.log 2 + Real.exp (-1) := by
  set R : ℝ := (1 + r) / 2 with hR_def
  set ρ : ℝ := max r (1 / 4) with hρ_def
  have hρpos : 0 < ρ := by
    rw [hρ_def]
    exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρR : ρ < R := by
    rw [hρ_def, hR_def]
    simpa [logDerivRho, logDerivOuter] using logDerivRho_lt_outer hr0 hr1
  have hlog : AnalyticOnNhd ℂ (logDeriv g) (closedBall 0 R) := by
    change AnalyticOnNhd ℂ (fun x => deriv g x / g x) (closedBall 0 R)
    exact hg.deriv.div hg (fun w hw => hn w hw)
  have hlog_ball : DifferentiableOn ℂ (logDeriv g) (ball 0 R) :=
    (hlog.mono ball_subset_closedBall).differentiableOn
  have hmono : ValueDistribution.proximity (logDeriv g) ⊤ r ≤
      ValueDistribution.proximity (logDeriv g) ⊤ ρ :=
    DifferentiableOn.proximity_top_mono (R := R) hlog_ball hr0.le (le_logDerivRho r) hρR
  have hbound := AnalyticOnNhd.proximity_logDeriv_top_le (R := R) (r := ρ) hg hn h0 hρpos hρR
  exact hmono.trans (by simpa [hR_def, hρ_def] using hbound)

/-- **Uniform logarithmic-derivative transfer with no `1/r` factor.** Under the hypotheses of
`proximity_logDeriv_le_transferRadius`,
`m(r, g'/g) ≤ log⁺ (16 * m(R, g) * R / (1 - r)) + log 2 + exp (-1)`. -/
theorem proximity_logDeriv_le_uniform {g : ℂ → ℂ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 ((1 + r) / 2)))
    (hn : ∀ w ∈ closedBall 0 ((1 + r) / 2), g w ≠ 0) (h0 : ‖g 0‖ = 1) :
    ValueDistribution.proximity (logDeriv g) ⊤ r ≤
      log⁺ (16 * ValueDistribution.proximity g ⊤ ((1 + r) / 2) * ((1 + r) / 2) / (1 - r)) +
        Real.log 2 + Real.exp (-1) := by
  set R : ℝ := (1 + r) / 2 with hR_def
  set ρ : ℝ := max r (1 / 4) with hρ_def
  have hRpos : 0 < R := by rw [hR_def]; linarith
  have hρge : (1 / 4 : ℝ) ≤ ρ := by rw [hρ_def]; exact le_max_right _ _
  have hgap : (1 - r) / 4 ≤ R - ρ := by
    rw [hρ_def, hR_def]
    simpa [logDerivRho, logDerivOuter] using outer_sub_logDerivRho_ge hr0 hr1
  have hRgap : 0 < R - ρ := by linarith
  have hbase := proximity_logDeriv_le_transferRadius (g := g) (r := r) hr0 hr1 hg hn h0
  have hm : 0 ≤ ValueDistribution.proximity g ⊤ R := ValueDistribution.proximity_nonneg R
  have hprod : (1 / ρ) * (1 / (R - ρ)) ≤ 16 / (1 - r) := by
    have h1 : 1 / ρ ≤ 4 := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hρge)]
      linarith
    have h2 : 1 / (R - ρ) ≤ 4 / (1 - r) := by
      rw [div_le_div_iff₀ hRgap (by linarith)]
      nlinarith
    calc (1 / ρ) * (1 / (R - ρ)) ≤ 4 * (1 / (R - ρ)) := by gcongr
      _ ≤ 4 * (4 / (1 - r)) := by gcongr
      _ = 16 / (1 - r) := by ring
  have hratio : ValueDistribution.proximity g ⊤ R / ρ * R / (R - ρ) ≤
      16 * ValueDistribution.proximity g ⊤ R * R / (1 - r) := by
    have hnonneg : 0 ≤ ValueDistribution.proximity g ⊤ R * R := mul_nonneg hm hRpos.le
    calc ValueDistribution.proximity g ⊤ R / ρ * R / (R - ρ)
        = ValueDistribution.proximity g ⊤ R * R * ((1 / ρ) * (1 / (R - ρ))) := by
          field_simp
      _ ≤ ValueDistribution.proximity g ⊤ R * R * (16 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hprod hnonneg
      _ = 16 * ValueDistribution.proximity g ⊤ R * R / (1 - r) := by
          field_simp
  have hratio_nonneg : 0 ≤ ValueDistribution.proximity g ⊤ R / ρ * R / (R - ρ) := by positivity
  have hlog := posLog_le_posLog (by linarith) hratio
  calc ValueDistribution.proximity (logDeriv g) ⊤ r
      ≤ log⁺ (ValueDistribution.proximity g ⊤ R / ρ * R / (R - ρ)) +
          Real.log 2 + Real.exp (-1) := by
        simpa [hR_def, hρ_def] using hbase
    _ ≤ log⁺ (16 * ValueDistribution.proximity g ⊤ R * R / (1 - r)) +
          Real.log 2 + Real.exp (-1) := by
        linarith [hlog]

end TauCeti
