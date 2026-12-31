/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
public import Mathlib.Probability.Distributions.Pareto
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Percolation.BallUnion.AnnulusSubcritical
import TauCeti.Probability.Percolation.BallUnion.SmallIntensity

/-!
# Worked example: the Boolean model with Pareto radii at small intensity

The Pareto law of threshold `1` and shape `r > 0` has the density `r * ρ ^ (-r - 1)` on `[1, ∞)`,
and its moment of order `q ≥ 0` is finite exactly when `q < r`. For the Boolean model on `ℝ^d` with
these radii, the general criteria become conditions on the shape `r`.

* `TauCeti.annulusSubcriticalSet_paretoMeasure_nonempty_iff`: some positive intensity is
  annulus-subcritical if and only if `d < r`.
* `TauCeti.eventually_lintegral_clusterDiam_rpow_paretoMeasure_lt_top_iff`: for `d ≥ 1` and `s > 0`,
  the diameter of the cluster of the origin has a finite moment of order `s` at all small
  intensities if and only if `d + s < r`.
* For `d = 1` and `r = 3` the density is `3 * ρ ^ (-4)`: the moment of order `s` is finite at small
  intensities exactly when `s < 2`, so the mean is finite and the second moment is not.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {d : ℕ} {r s : ℝ}

/-- The moment of order `q ≥ 0` of a Pareto law of threshold `1`, as an integral in `ℝ≥0∞`. -/
private theorem lintegral_ofReal_rpow_paretoMeasure_lt_top_iff (hr : 0 < r) {q : ℝ} (hq : 0 ≤ q) :
    ∫⁻ ρ, ENNReal.ofReal ρ ^ q ∂paretoMeasure 1 r < ∞ ↔ q < r := by
  have hnonneg : ∀ᵐ ρ ∂paretoMeasure 1 r, 0 ≤ ρ :=
    (ae_paretoMeasure_mem_Ici 1 r).mono fun ρ hρ ↦ zero_le_one.trans hρ
  rw [← integrable_rpow_paretoMeasure_iff one_pos hr q, ← lintegral_ofReal_ne_top_iff_integrable
    (by fun_prop) (hnonneg.mono fun ρ hρ ↦ Real.rpow_nonneg hρ q), lt_top_iff_ne_top]
  rw [lintegral_congr_ae (hnonneg.mono fun ρ hρ ↦ ENNReal.ofReal_rpow_of_nonneg hρ hq)]

/-- With Pareto radii of threshold `1` and shape `r`, some positive intensity is annulus-subcritical
on `ℝ^d` if and only if `d < r`. -/
theorem annulusSubcriticalSet_paretoMeasure_nonempty_iff (hr : 0 < r) :
    haveI := isProbabilityMeasure_paretoMeasure one_pos hr
    (annulusSubcriticalSet d (paretoMeasure 1 r)).Nonempty ↔ (d : ℝ) < r := by
  have := isProbabilityMeasure_paretoMeasure one_pos hr
  rw [annulusSubcriticalSet_nonempty_iff,
    ← lintegral_ofReal_rpow_paretoMeasure_lt_top_iff hr d.cast_nonneg]
  simp

/-- With Pareto radii of threshold `1` and shape `r`, the diameter of the cluster of the origin has
a finite moment of order `s > 0` at all small intensities if and only if `d + s < r`. -/
theorem eventually_lintegral_clusterDiam_rpow_paretoMeasure_lt_top_iff (hd : d ≠ 0) (hs : 0 < s)
    (hr : 0 < r) :
    haveI := isProbabilityMeasure_paretoMeasure one_pos hr
    (∀ᶠ γ : ℝ≥0 in 𝓝 0, ∫⁻ μ, μ.clusterDiam ^ s ∂booleanLaw d γ (paretoMeasure 1 r) < ∞) ↔
      d + s < r := by
  have := isProbabilityMeasure_paretoMeasure one_pos hr
  rw [eventually_lintegral_clusterDiam_rpow_lt_top_iff hd hs,
    lintegral_ofReal_rpow_paretoMeasure_lt_top_iff hr (by positivity)]

/-- On the line, with the density `3 * ρ ^ (-4)` on `[1, ∞)` for the radius, the diameter has a
finite moment of order `s > 0` at all small intensities if and only if `s < 2`. -/
example (hs : 0 < s) :
    haveI := isProbabilityMeasure_paretoMeasure one_pos (r := 3) three_pos
    (∀ᶠ γ : ℝ≥0 in 𝓝 0, ∫⁻ μ, μ.clusterDiam ^ s ∂booleanLaw 1 γ (paretoMeasure 1 3) < ∞) ↔
      s < 2 := by
  refine (eventually_lintegral_clusterDiam_rpow_paretoMeasure_lt_top_iff one_ne_zero hs
    three_pos).trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;> norm_num at * <;> linarith

end TauCeti
