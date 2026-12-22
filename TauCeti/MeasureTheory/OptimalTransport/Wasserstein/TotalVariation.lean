/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Measure.TotalVariation.Coupling

/-!
# Total variation and the `1`-Wasserstein distance on separated spaces

On a space whose distinct points are at distance at least `r`, the ground distance is at least `r`
wherever the two coordinates of a coupling differ. With the coupling inequality, which bounds the
total variation distance by twice the probability that the coordinates differ, this bounds the
total variation distance by the `1`-Wasserstein distance:

```text
r * etvDist μ ν ≤ 2 * wassersteinEDist 1 μ ν.
```

The factor two comes from Mathlib's normalization of `MeasureTheory.etvDist`, under which the
distance between probability measures lies in `[0, 2]`. The comparison turns contraction estimates
for the Wasserstein distance, such as those given by path coupling for Markov chains, into total
variation bounds.

## Main statements

* `TauCeti.mul_etvDist_le_two_mul_wassersteinEDist_one`: on a space whose distinct points are at
  extended distance at least `r`, `r * etvDist μ ν ≤ 2 * wassersteinEDist 1 μ ν` for every finite
  measure `μ`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 14.1 and the proof of
  Corollary 14.8.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] [EDist X] {μ ν : Measure X} {r : ℝ≥0∞}

/-- **Total variation is at most the `1`-Wasserstein distance on separated spaces.** If distinct
points are at extended distance at least `r`, then `r * etvDist μ ν ≤ 2 * wassersteinEDist 1 μ ν`
for every finite measure `μ`. No measurability of the ground distance is assumed: a coupling for
which it is not almost everywhere strongly measurable has infinite objective. -/
theorem mul_etvDist_le_two_mul_wassersteinEDist_one [IsFiniteMeasure μ]
    (hr : ∀ x y : X, x ≠ y → r ≤ edist x y) :
    r * etvDist μ ν ≤ 2 * wassersteinEDist 1 μ ν := by
  suffices h : r * etvDist μ ν / 2 ≤ wassersteinEDist 1 μ ν by
    rw [← ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top (b := r * etvDist μ ν)]
    gcongr
  refine le_wassersteinEDist fun γ hγ ↦ ENNReal.div_le_of_le_mul ?_
  -- Where the coordinates differ, the ground distance is at least `r`.
  have hne : r * γ {z | z.1 ≠ z.2} ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 γ := by
    by_cases hd : AEStronglyMeasurable (fun z : X × X ↦ edist z.1 z.2) γ
    · rw [eLpNorm_one_eq_lintegral_eNorm hd]
      calc r * γ {z | z.1 ≠ z.2} ≤ r * γ {z | r ≤ edist z.1 z.2} := by
            gcongr
            exact hr _ _
        _ ≤ ∫⁻ z, edist z.1 z.2 ∂γ := mul_meas_ge_le_lintegral₀ hd.aemeasurable r
        _ = ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂γ := by simp only [eNorm_eq_self]
    · simp [eLpNorm_of_not_aestronglyMeasurable hd]
  calc r * etvDist μ ν ≤ r * (2 * γ {z | z.1 ≠ z.2}) := by
        gcongr
        exact hγ.etvDist_le_two_mul_measure_ne
    _ = 2 * (r * γ {z | z.1 ≠ z.2}) := by ring
    _ ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 1 γ * 2 := by
        rw [mul_comm]
        gcongr

end TauCeti
