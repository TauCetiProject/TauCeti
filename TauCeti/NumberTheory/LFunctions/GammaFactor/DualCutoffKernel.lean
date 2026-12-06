/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.GammaFactor.Vertical
public import TauCeti.NumberTheory.LSeries.ApproximateFunctionalEquation

/-!
# The dual Mellin cutoff kernel of an analytic L-function

For an analytic L-function record `d`, the dual gamma quotient `G(w) = γ^∨(1 - w) / γ(w)` is
holomorphic on every half-plane `Re w < κ` with `κ ≤ 1 + Re μ` and `κ ≤ 1 + Re ν` for all shifts
(`TauCeti.LFunctions.AnalyticLFunctionData.differentiableOn_dual_gammaFactor_one_sub_div`) and has
vertical-strip growth
(`TauCeti.LFunctions.AnalyticLFunctionData.hasVerticalStripGrowth_dual_gammaFactor_div`). The
contour-shift bounds of `TauCeti.NumberTheory.LSeries.ApproximateFunctionalEquation` therefore
apply to its dual Mellin cutoff kernel `F₂(φ, G, β, x)`.

## Main results

* `TauCeti.LFunctions.AnalyticLFunctionData.exists_norm_dualMellinCutoffKernel_le_rpow`,
  `TauCeti.LFunctions.AnalyticLFunctionData.exists_norm_dualMellinCutoffKernel_le_one_add_rpow`:
  the bounds `C x^{-c}` and `C (1 + x^{-c})` for the dual gamma quotient of an analytic
  L-function record.

## References

* W. Luo, Z. Rudnick and P. Sarnak, *On Selberg's eigenvalue conjecture*, Geom. Funct. Anal. 5
  (1995), 387–401, Lemma 3.1.
-/

public section

open Set

namespace TauCeti.LFunctions.AnalyticLFunctionData

open scoped ContDiff

variable {φ : ℝ → ℂ} {β : ℂ} {κ : ℝ}

/-- **Decay of the dual kernel of an L-function.** For the dual gamma quotient
`G(w) = γ^∨(1 - w) / γ(w)` of an analytic L-function record whose shifts satisfy
`κ ≤ 1 + Re μ` and `κ ≤ 1 + Re ν`, a smooth cutoff `φ` with compact positive closed support,
`Re β - κ < 2` and every `c ≥ 0` with `Re β - κ < c`, `‖F₂(φ, G, β, x)‖ ≤ C x^{-c}` for all
`x > 0`. -/
theorem exists_norm_dualMellinCutoffKernel_le_rpow (d : AnalyticLFunctionData)
    (hR : ∀ μ ∈ d.gammaR, κ ≤ 1 + μ.re) (hC : ∀ ν ∈ d.gammaC, κ ≤ 1 + ν.re)
    (hφ : ContDiffOn ℝ ∞ φ (Ioi 0)) (hφc : IsCompact (tsupport φ ∩ Ioi 0))
    (hβ : β.re - κ < 2) {c : ℝ} (hc₀ : β.re - κ < c) (hc0 : 0 ≤ c) :
    ∃ C, ∀ x, 0 < x →
      ‖dualMellinCutoffKernel φ (fun w ↦ d.dual.gammaFactor (1 - w) / d.gammaFactor w) β x‖ ≤
        C * x ^ (-c) :=
  TauCeti.exists_norm_dualMellinCutoffKernel_le_rpow hφ hφc
    (d.differentiableOn_dual_gammaFactor_one_sub_div hR hC)
    d.hasVerticalStripGrowth_dual_gammaFactor_div hβ hc₀ hc0

/-- **Size of the dual kernel of an L-function near `0`.** For the dual gamma quotient
`G(w) = γ^∨(1 - w) / γ(w)` of an analytic L-function record whose shifts satisfy
`κ ≤ 1 + Re μ` and `κ ≤ 1 + Re ν`, a smooth cutoff `φ` with compact positive closed support,
`Re β - κ < 2` and every `c` with `Re β - κ < c`, `‖F₂(φ, G, β, x)‖ ≤ C (1 + x^{-c})` for all
`x > 0`. -/
theorem exists_norm_dualMellinCutoffKernel_le_one_add_rpow (d : AnalyticLFunctionData)
    (hR : ∀ μ ∈ d.gammaR, κ ≤ 1 + μ.re) (hC : ∀ ν ∈ d.gammaC, κ ≤ 1 + ν.re)
    (hφ : ContDiffOn ℝ ∞ φ (Ioi 0)) (hφc : IsCompact (tsupport φ ∩ Ioi 0))
    (hβ : β.re - κ < 2) {c : ℝ} (hc₀ : β.re - κ < c) :
    ∃ C, ∀ x, 0 < x →
      ‖dualMellinCutoffKernel φ (fun w ↦ d.dual.gammaFactor (1 - w) / d.gammaFactor w) β x‖ ≤
        C * (1 + x ^ (-c)) :=
  TauCeti.exists_norm_dualMellinCutoffKernel_le_one_add_rpow hφ hφc
    (d.differentiableOn_dual_gammaFactor_one_sub_div hR hC)
    d.hasVerticalStripGrowth_dual_gammaFactor_div hβ hc₀

end TauCeti.LFunctions.AnalyticLFunctionData
