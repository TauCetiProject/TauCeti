/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Limit

/-!
# Random elements of `ℓᵖ` with Gaussian coordinates

Let `E` be a separable real normed space, `ι` a countable index type and `1 ≤ p < ∞`. If the
coordinates of a random element `Y` of `ℓᵖ(ι, E)` form a Gaussian process, then `Y` has a Gaussian
law on `ℓᵖ(ι, E)`. Indeed, it is the almost sure limit of its finite truncations, which are linear
images of Gaussian vectors. Almost everywhere measurability of `Y` is part of
the conclusion, and neither a bound on the moments of the coordinates nor their independence is
assumed. For `p = ∞` the statement fails, since `Y` need not be measurable for the Borel σ-algebra
of `ℓ^∞(ι, E)`.

## Main results

* `ProbabilityTheory.IsGaussianProcess.hasGaussianLaw_lp`: a random element of `ℓᵖ(ι, E)` whose
  coordinates form a Gaussian process has a Gaussian law.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace ProbabilityTheory

/-- **Random sequences with Gaussian coordinates are Gaussian in `ℓᵖ`.** Let `1 ≤ p < ∞`, let `ι`
be countable, and let `E` be a separable real normed space. If the coordinates of
`Y : Ω → ℓᵖ(ι, E)` form a Gaussian process, then `Y` has a Gaussian law. -/
theorem IsGaussianProcess.hasGaussianLaw_lp {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [Countable ι] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    [MeasurableSpace (lp (fun _ : ι ↦ E) p)]
    [BorelSpace (lp (fun _ : ι ↦ E) p)] {Y : Ω → lp (fun _ : ι ↦ E) p}
    (hY : IsGaussianProcess (fun i ω ↦ Y ω i) P) :
    HasGaussianLaw Y P := by
  classical
  -- The truncation of `Y` to a finite set `s` is a linear image of the vector `(Y i)_{i ∈ s}`.
  have hs (s : Finset ι) : HasGaussianLaw (fun ω ↦ ∑ i ∈ s, lp.single p i (Y ω i)) P := by
    have h := (hY.hasGaussianLaw s).map_fun (∑ i : s,
      (lp.singleContinuousLinearMap ℝ (fun _ : ι ↦ E) p i).comp (.proj i))
    simpa [Finset.sum_attach s fun i ↦ lp.single p i (Y _ i)] using h
  have hlim (ω : Ω) := lp.hasSum_single hp (Y ω)
  exact hasGaussianLaw_of_ae_tendsto (l := atTop) hs
    (aemeasurable_of_tendsto_metrizable_ae _ (fun s ↦ (hs s).aemeasurable) (.of_forall hlim))
    (.of_forall hlim)

end ProbabilityTheory
