/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Distance
public import TauCeti.MeasureTheory.Integral.PrekopaLeindler.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-!
# Log-concavity of the masses of parallel sets

For a measure satisfying Prékopa–Leindler, the masses of the sublevel sets of distance to a
convex set form a log-concave function of the radius. For a finite measure giving the original
set positive mass, the logarithm of this mass is concave on the nonnegative half-line.
This gives monotonicity of the secant slopes used to define outer Minkowski content.

## References

* A. Prékopa, *Logarithmic concave measures with application to stochastic programming*,
  Acta Scientiarum Mathematicarum **32** (1971), 301–316.
-/

public section

open Metric MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {C : Set E}

/-- Prékopa–Leindler makes the masses of the distance sublevel sets of a convex set log-concave
in the radius. Negative radii have mass zero. -/
theorem Convex.logConcave_measure_infDist (hC : Convex ℝ C)
    (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) :
    TauCeti.LogConcave (fun r : ℝ ↦ μ {x | infDist x C ≤ r}) := by
  have hc : Convex ℝ {p : ℝ × E | infDist p.2 C ≤ p.1} := by
    simpa using
      hC.convexOn_infDist.convex_epigraph.linear_preimage (LinearEquiv.prodComm ℝ ℝ E).toLinearMap
  exact hc.logConcave_measure_preimage_prodMk hμ
    (isClosed_le ((continuous_infDist_pt C).comp continuous_snd) continuous_fst).measurableSet

/-- For a finite Prékopa–Leindler measure and a convex set of positive mass, the logarithm of
its distance-sublevel mass is concave for nonnegative radii. -/
theorem Convex.concaveOn_log_measureReal_infDist [IsFiniteMeasure μ] (hC : Convex ℝ C)
    (hμ : ∀ ⦃θ : ℝ⦄, 0 ≤ θ → θ ≤ 1 → μ.HasPrekopaLeindler θ) (hpos : 0 < μ C) :
    ConcaveOn ℝ (Ici 0) (fun r : ℝ ↦ Real.log (μ.real {x | infDist x C ≤ r})) := by
  have hmass (r : ℝ) (hr : 0 ≤ r) : 0 < μ.real {x | infDist x C ≤ r} := by
    apply ENNReal.toReal_pos (ne_of_gt (hpos.trans_le (measure_mono ?_))) (measure_ne_top _ _)
    intro x hx
    exact (infDist_zero_of_mem hx).trans_le hr
  refine ⟨convex_Ici 0, fun r hr s hs a b ha hb hab ↦ ?_⟩
  have h := (hC.logConcave_measure_infDist hμ).rpow_mul_rpow_le (x := r) (y := s) ha hb hab
  have hreal := ENNReal.toReal_mono (measure_ne_top μ _) h
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← measureReal_def] at hreal
  have hl := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos (hmass r hr) _)
    (Real.rpow_pos_of_pos (hmass s hs) _)) hreal
  simpa only [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos (hmass r hr) _))
    (ne_of_gt (Real.rpow_pos_of_pos (hmass s hs) _)), Real.log_rpow (hmass r hr),
    Real.log_rpow (hmass s hs), smul_eq_mul] using hl
