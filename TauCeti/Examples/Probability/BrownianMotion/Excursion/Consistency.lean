/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.BrownianMotion.Excursion.Consistency

/-!
# The marginal densities of the excursion need the killed transition density

The two-time marginal density of the normalized Brownian excursion has total mass `1`. The example
below replaces the transition density `p*` of Brownian motion killed at `0` by the free transition
density `p`. As `p* < p` on `(0, ∞)²`, the total mass becomes larger than `1`, so the product with
`p` is not a probability density.
-/

open MeasureTheory Set Real ProbabilityTheory TauCeti

example {s u : ℝ} (hs : 0 < s) (hsu : s < u) (hu : u < 1) :
    1 < ∫⁻ x in univ.pi fun _ : Fin 2 ↦ Ioi (0 : ℝ), ENNReal.ofReal
      (2 * √(2 * π) * hittingDensity s (x 0) * gaussianPDFReal (x 0) (u - s).toNNReal (x 1) *
        hittingDensity (1 - u) (x 1)) := by
  have ht : StrictMono ![s, u] := by simpa [Fin.strictMono_iff_lt_succ] using hsu
  have hmass := lintegral_excursionDensity ht (by simpa using hs) (by simpa using hu)
  rw [← hmass]
  refine lintegral_strict_mono (fun h ↦ by simp [h] at hmass)
    (by simp only [gaussianPDFReal]; fun_prop) (hmass ▸ ENNReal.one_ne_top) ?_
  filter_upwards [ae_restrict_mem (.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
  have hq0 := hittingDensity_pos hs (hx 0 (mem_univ 0))
  have hq1 := hittingDensity_pos (sub_pos.2 hu) (hx 1 (mem_univ 1))
  have hlt := killedHeatKernel_lt_gaussianPDFReal (sub_pos.2 hsu) (x 0) (x 1)
  have hpos := gaussianPDFReal_pos (x 0) _ (x 1) (toNNReal_pos.2 (sub_pos.2 hsu)).ne'
  have hprod : 2 * √(2 * π) * hittingDensity s (x 0) * killedHeatKernel (u - s) (x 0) (x 1) *
      hittingDensity (1 - u) (x 1) < 2 * √(2 * π) * hittingDensity s (x 0) *
        gaussianPDFReal (x 0) (u - s).toNNReal (x 1) * hittingDensity (1 - u) (x 1) := by
    gcongr
  rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  simpa [excursionDensity_def] using hprod
