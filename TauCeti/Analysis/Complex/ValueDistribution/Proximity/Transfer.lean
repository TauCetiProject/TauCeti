/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ValueDistribution.Proximity.LogDeriv

/-!
# Transfer of the zero-free logarithmic-derivative estimate from small radii

This file supplies the elementary radius choice used in the proof of Calegari–Dimitrov–Tang,
Corollary 6.2.9: the zero-free logarithmic-derivative estimate is applied with inner radius
`ρ = max r (1/4)` and outer radius `R = (1 + r) / 2`.  The inner radius `ρ` is bounded below by
`1/4` and equals `r` once `r ≥ 1/4`.

The starting point is the central-form estimate
`AnalyticOnNhd.proximity_logDeriv_top_le_sq_sub_sq` (Calegari–Dimitrov–Tang, Lemma 6.1.7),
which gives `m(r, g'/g) ≤ log⁺ (4 R m(R, g) / (R² - r²)) + e⁻¹` whenever `|r| < R`.  For
`0 ≤ r < 1`, the radius choice `R = (1 + r) / 2` and `ρ = max r (1/4)` satisfies
`2 ρ (R - ρ) ≤ R² - r²`, and `Real.posLog_mul` converts the resulting factor `2` into the
additive `log 2` term.  The resulting bound is
`m(r, g'/g) ≤ log⁺ ((m(R, g) / ρ) R / (R - ρ)) + log 2 + e⁻¹`.

For comparison, `AnalyticOnNhd.proximity_top_mono` is the radial monotonicity of proximity and
`AnalyticOnNhd.proximity_logDeriv_top_le` is the `1/r` form of the same Lemma 6.1.7 estimate; the
present theorem is the `1/ρ ≤ 4` transfer form.

## Main results

* `TauCeti.one_div_four_le_max`, `TauCeti.max_lt_outer`, `TauCeti.outer_lt_one`,
  `TauCeti.one_sub_div_four_le_outer_sub_max`: explicit radius inequalities for
  `ρ = max r (1/4)` and `R = (1 + r) / 2`;
* `AnalyticOnNhd.proximity_logDeriv_top_le_of_lt_one`: the zero-free logarithmic-derivative
  estimate at `ρ = max r (1/4)`, transferred to `r` with outer radius `R = (1 + r) / 2`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), Lemma 6.1.7 and the proof of Corollary 6.2.9, p. 683.
-/

public section

open Complex Filter Metric Real Set ValueDistribution
open scoped Topology

namespace TauCeti

/-- The inner radius `max r (1/4)` is at least `1/4`. -/
theorem one_div_four_le_max (r : ℝ) : 1 / 4 ≤ max r (1 / 4) :=
  le_max_right r (1 / 4)

/-- For `0 ≤ r < 1`, the inner radius `max r (1/4)` is below `(1 + r) / 2`. -/
theorem max_lt_outer {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    max r (1 / 4) < (1 + r) / 2 := by
  rw [max_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- For `r < 1`, the outer radius `(1 + r) / 2` is below `1`. -/
theorem outer_lt_one {r : ℝ} (hr1 : r < 1) : (1 + r) / 2 < 1 := by
  linarith

/-- For `0 ≤ r < 1`, the gap `(1 + r) / 2 - max r (1/4)` is at least `(1 - r) / 4`. -/
theorem one_sub_div_four_le_outer_sub_max {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 - r) / 4 ≤ (1 + r) / 2 - max r (1 / 4) := by
  by_cases h : r ≤ 1 / 4
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left (le_of_not_ge h)]
    linarith

/-- For `0 ≤ r`, the radius choice satisfies `2 ρ (R - ρ) ≤ R² - r²`, where
`ρ = max r (1/4)` and `R = (1 + r) / 2`. -/
theorem two_mul_max_mul_sub_le {r : ℝ} (hr0 : 0 ≤ r) :
    2 * max r (1 / 4) * ((1 + r) / 2 - max r (1 / 4)) ≤
      ((1 + r) / 2) ^ 2 - r ^ 2 := by
  by_cases h : r ≤ 1 / 4
  · rw [max_eq_right h]
    nlinarith [hr0, h]
  · rw [max_eq_left (le_of_not_ge h)]
    nlinarith [hr0, h, sq_nonneg (r - 1)]

end TauCeti

namespace AnalyticOnNhd

open TauCeti

/-- **Zero-free logarithmic-derivative estimate with the inner radius `max r (1/4)`.**
For `0 ≤ r < 1`, if `g` is analytic and zero-free on `closedBall 0 ((1+r)/2)` with
`‖g 0‖ = 1`, then
`m(r, g'/g) ≤ log⁺((m(R,g)/ρ) R/(R−ρ)) + log 2 + e⁻¹` with `ρ = max r (1/4)` and
`R = (1+r)/2`; the factor `1/r` of `AnalyticOnNhd.proximity_logDeriv_top_le` is replaced by
the bounded factor `1/ρ ≤ 4`. -/
theorem proximity_logDeriv_top_le_of_lt_one {g : ℂ → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 ((1 + r) / 2)))
    (hn : ∀ w ∈ closedBall 0 ((1 + r) / 2), g w ≠ 0)
    (h0 : ‖g 0‖ = 1) :
    ValueDistribution.proximity (logDeriv g) ⊤ r ≤
      Real.posLog ((ValueDistribution.proximity g ⊤ ((1 + r) / 2) / max r (1 / 4)) *
          ((1 + r) / 2) / (((1 + r) / 2) - max r (1 / 4))) +
        Real.log 2 + Real.exp (-1) := by
  set R : ℝ := (1 + r) / 2 with hRdef
  set ρ : ℝ := max r (1 / 4) with hρdef
  set m : ℝ := ValueDistribution.proximity g ⊤ R with _hmdef
  have hRpos : 0 < R := by rw [hRdef]; linarith
  have hρR : ρ < R := by rw [hρdef, hRdef]; exact max_lt_outer hr0 hr1
  have hρpos : 0 < ρ := by
    rw [hρdef]
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) (one_div_four_le_max r)
  have hRρ : 0 < R - ρ := sub_pos.mpr hρR
  have hR2 : 0 < R ^ 2 - r ^ 2 := by
    have hRr : 0 < R - r := by rw [hRdef]; linarith
    have hRr' : 0 < R + r := by rw [hRdef]; linarith
    rw [sq_sub_sq R r]
    exact mul_pos hRr' hRr
  have hm : 0 ≤ m := proximity_nonneg R
  have hgeo : 2 * ρ * (R - ρ) ≤ R ^ 2 - r ^ 2 := by
    rw [hρdef, hRdef]
    exact two_mul_max_mul_sub_le hr0
  have h4 : 4 * R * m / (R ^ 2 - r ^ 2) ≤ 2 * (m / ρ * R / (R - ρ)) := by
    have hρne : ρ ≠ 0 := hρpos.ne'
    have hRρne : R - ρ ≠ 0 := hRρ.ne'
    have hR2ne : R ^ 2 - r ^ 2 ≠ 0 := hR2.ne'
    rw [div_le_iff₀ hR2]
    have hright : 2 * (m / ρ * R / (R - ρ)) * (R ^ 2 - r ^ 2) =
        2 * m * R * (R ^ 2 - r ^ 2) / (ρ * (R - ρ)) := by
      field_simp [hρne, hRρne]
    rw [hright]
    rw [le_div_iff₀ (mul_pos hρpos hRρ)]
    have hmul := mul_le_mul_of_nonneg_left hgeo (by positivity : 0 ≤ 2 * R * m)
    nlinarith [hmul]
  have hcentral : ValueDistribution.proximity (logDeriv g) ⊤ r ≤
      Real.posLog (4 * R * m / (R ^ 2 - r ^ 2)) + Real.exp (-1) := by
    have hrR : |r| < R := by rw [abs_of_nonneg hr0]; rw [hRdef]; linarith
    simpa [R, m] using hg.proximity_logDeriv_top_le_sq_sub_sq hn h0 hrR
  have hpos : 0 ≤ 4 * R * m / (R ^ 2 - r ^ 2) := by
    have : 0 ≤ 4 * R * m := by positivity
    exact div_nonneg this hR2.le
  have hstep : Real.posLog (4 * R * m / (R ^ 2 - r ^ 2)) ≤
      Real.posLog 2 + Real.posLog (m / ρ * R / (R - ρ)) := by
    calc Real.posLog (4 * R * m / (R ^ 2 - r ^ 2))
        ≤ Real.posLog (2 * (m / ρ * R / (R - ρ))) :=
          Real.posLog_le_posLog (by linarith) h4
      _ ≤ Real.posLog 2 + Real.posLog (m / ρ * R / (R - ρ)) := Real.posLog_mul
  rw [Real.posLog_eq_log (x := 2) (by norm_num)] at hstep
  have htarget : ValueDistribution.proximity (logDeriv g) ⊤ r ≤
      Real.posLog (m / ρ * R / (R - ρ)) + Real.log 2 + Real.exp (-1) := by
    linarith
  simpa [R, ρ, m] using htarget

end AnalyticOnNhd
