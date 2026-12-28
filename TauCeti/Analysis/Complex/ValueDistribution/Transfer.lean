/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ValueDistribution.Disc.Characteristic
public import TauCeti.Analysis.Complex.ValueDistribution.Proximity.LogDeriv

/-!
# Uniform transfer from small radii for holomorphic proximity

This file proves Layer 9.5 of `ConformalMappingPartII`: the elementary radius choice for
transferring a proximity estimate from a small radius `r` to the fixed inner radius
`max r 1/4`, and its application to the zero-free logarithmic-derivative estimate (9.4).

For `0 < r < 1` put `ρ = max r (1/4)` and `R = (1 + r) / 2`.  Then `ρ ≥ 1/4`, `ρ < R` and
`R - ρ ≥ (1 - r) / 4`.  If `h` is holomorphic on the unit disc, radial monotonicity gives
`m(r, h) ≤ m(ρ, h)`; in particular `m(r, g'/g) ≤ m(ρ, g'/g)` when `g` is holomorphic and
zero-free, so the zero-free logarithmic-derivative bound at `ρ` has the uniform factor `1/ρ ≤ 4`
instead of `1/r`.

## Main results

* `TauCeti.transferInnerRadius`, `TauCeti.transferOuterRadius`: `ρ = max r (1/4)`,
  `R = (1 + r) / 2`.
* `TauCeti.transfer_radius_bounds`: `ρ ≥ 1/4`, `ρ < R`, `R - ρ ≥ (1 - r) / 4`.
* `AnalyticOnNhd.proximity_top_le_transfer`: `m(r, h) ≤ m(ρ, h)` for `h` holomorphic on `𝔻`.
* `AnalyticOnNhd.proximity_logDeriv_top_le_transfer`: the 9.4 bound at `ρ` transferred to `r`,
  with the outer radius `R = (1 + r) / 2`.

## References

* F. Calegari, V. Dimitrov and Y. Tang, *The unbounded denominators conjecture*, J. Amer. Math.
  Soc. 38 (2025), proof of Corollary 6.2.9, p. 683.
-/

public section

open Complex Filter Metric Real Set ValueDistribution
open scoped Topology

namespace TauCeti

/-- The inner radius used in the 9.5 transfer: `ρ = max r (1/4)`. -/
noncomputable def transferInnerRadius (r : ℝ) : ℝ :=
  max r (1 / 4)

/-- The outer radius used in the 9.5 transfer: `R = (1 + r) / 2`. -/
noncomputable def transferOuterRadius (r : ℝ) : ℝ :=
  (1 + r) / 2

/-- The elementary radius inequalities of 9.5, for `0 < r < 1`. -/
theorem transfer_radius_bounds {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    1 / 4 ≤ transferInnerRadius r ∧
      transferInnerRadius r < transferOuterRadius r ∧
      (1 - r) / 4 ≤ transferOuterRadius r - transferInnerRadius r := by
  have hρ : transferInnerRadius r = max r (1 / 4) := rfl
  have hR : transferOuterRadius r = (1 + r) / 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hρ]
    exact le_max_right r (1 / 4)
  · rw [hρ, hR]
    exact max_lt (by linarith) (by linarith)
  · rw [hρ, hR]
    by_cases h : r ≤ 1 / 4
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left (le_of_not_ge h)]
      linarith

end TauCeti

namespace AnalyticOnNhd

open TauCeti

/-- **9.5: transfer from a small radius to `ρ = max r (1/4)`.** If `h` is holomorphic on the
unit disc and `0 < r < 1`, then `m(r, h) ≤ m(max r (1/4), h)`. -/
theorem proximity_top_le_transfer {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ValueDistribution.proximity h ⊤ r ≤
      ValueDistribution.proximity h ⊤ (transferInnerRadius r) := by
  have hρ1 : transferInnerRadius r < 1 := by
    rw [transferInnerRadius]
    exact max_lt hr1 (by norm_num)
  have hana : AnalyticOnNhd ℂ h (closedBall 0 (transferInnerRadius r)) :=
    hh.mono (closedBall_subset_ball hρ1)
  exact hana.proximity_top_mono hr0.le (by rw [transferInnerRadius]; exact le_max_left r (1 / 4))

/-- **9.5 applied to 9.4: uniform zero-free logarithmic-derivative bound on the target radius.**
For `0 < r < 1`, if `g` is analytic and zero-free on a neighbourhood of `closedBall 0 ((1+r)/2)`
with `‖g 0‖ = 1`, then the bound `m(r, g'/g) ≤ log⁺((m(R,g)/ρ) R/(R−ρ)) + log 2 + 1/e` holds
with `ρ = max r (1/4)` and `R = (1+r)/2`, so the factor `1/r` is replaced by the uniform
`1/ρ ≤ 4`. -/
theorem proximity_logDeriv_top_le_transfer {g : ℂ → ℂ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 (transferOuterRadius r)))
    (hn : ∀ w ∈ closedBall 0 (transferOuterRadius r), g w ≠ 0)
    (h0 : ‖g 0‖ = 1) :
    ValueDistribution.proximity (logDeriv g) ⊤ r ≤
      Real.posLog ((ValueDistribution.proximity g ⊤ (transferOuterRadius r) /
          transferInnerRadius r) * transferOuterRadius r /
            (transferOuterRadius r - transferInnerRadius r)) +
        Real.log 2 + Real.exp (-1) := by
  have hb := transfer_radius_bounds hr0 hr1
  have hρ0 : 0 < transferInnerRadius r := by linarith [hb.1]
  have hρR : transferInnerRadius r < transferOuterRadius r := hb.2.1
  -- The logarithmic derivative is holomorphic on `closedBall 0 ρ`: `g` is analytic there,
  -- `g` never vanishes there, and the derivative of an analytic function is analytic.
  have hlog : AnalyticOnNhd ℂ (logDeriv g) (closedBall 0 (transferInnerRadius r)) := by
    intro z hz
    have hzR : z ∈ closedBall (0 : ℂ) (transferOuterRadius r) :=
      closedBall_subset_closedBall hρR.le hz
    have hgz : AnalyticAt ℂ g z := hg z hzR
    have hg'z : AnalyticAt ℂ (deriv g) z := hgz.deriv
    have hgne : g z ≠ 0 := hn z hzR
    exact (hg'z.div hgz hgne).congr (Eventually.of_forall fun w => by
      simp only [Pi.div_apply, logDeriv])
  have htransfer : ValueDistribution.proximity (logDeriv g) ⊤ r ≤
      ValueDistribution.proximity (logDeriv g) ⊤ (transferInnerRadius r) :=
    hlog.proximity_top_mono hr0.le (by rw [transferInnerRadius]; exact le_max_left r (1 / 4))
  have hbound : ValueDistribution.proximity (logDeriv g) ⊤ (transferInnerRadius r) ≤
      Real.posLog ((ValueDistribution.proximity g ⊤ (transferOuterRadius r) /
          transferInnerRadius r) * transferOuterRadius r /
            (transferOuterRadius r - transferInnerRadius r)) +
        Real.log 2 + Real.exp (-1) :=
    AnalyticOnNhd.proximity_logDeriv_top_le (g := g) (r := transferInnerRadius r)
      (R := transferOuterRadius r) hg hn h0 hρ0 hρR
  exact htransfer.trans hbound

end AnalyticOnNhd
