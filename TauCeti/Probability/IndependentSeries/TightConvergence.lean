/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.MeasureTheory.Measure.Tight.Dual
public import TauCeti.MeasureTheory.Measure.Tight.Reflection
public import TauCeti.Probability.IndependentSeries.Reflection

/-!
# Scalar convergence of symmetric series with a tight limit law

For independent sign-symmetric summands, convergence in probability against each continuous
real linear functional implies convergence in probability in norm to a specified random
vector whose law is tight. The scalar exceptional sets and rates may depend on the functional.

The normed target need not be complete or separable. Tightness is required only of the
specified limit law, not uniformly of the partial sums. The reflected-limit identity
`ProbabilityTheory.iIndepFun.reflected_limit_law` supplies uniform tightness of the errors,
and `MeasureTheory.IsTightMeasureSet.tendstoInMeasure_iff_dual` upgrades the scalar tests.
This gives the convergence-in-measure step in the Itô–Nisio theorem.

## References

* K. Itô and M. Nisio, *On the convergence of sums of independent Banach space valued
  random variables*, Osaka J. Math. **5** (1968), 35–48, Theorem 4.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open TauCeti.Probability (partialSum aestronglyMeasurable_partialSum)
open scoped Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure Ω} {Z : ℕ → Ω → E} {S : Ω → E}

/-- Scalar convergence in probability of independent symmetric partial sums to the evaluations
of one vector with tight law implies convergence in probability in norm to that vector. -/
theorem tendstoInMeasure_partialSum_of_dual_of_isTightMeasureSet
    (hi : iIndepFun Z μ) (hZ : ∀ i, AEStronglyMeasurable (Z i) μ)
    (hs : ∀ i, IdentDistrib (fun ω ↦ -Z i ω) (Z i) μ μ)
    (hS : AEStronglyMeasurable S μ) (ht : IsTightMeasureSet {μ.map S})
    (hc : ∀ L : StrongDual ℝ E,
      TendstoInMeasure μ (fun n ω ↦ L (partialSum Z n ω)) atTop (L ∘ S)) :
    TendstoInMeasure μ (partialSum Z) atTop S := by
  have herror (n : ℕ) : AEStronglyMeasurable (fun ω ↦ partialSum Z n ω - S ω) μ :=
    (aestronglyMeasurable_partialSum (fun i _ ↦ hZ i)).sub hS
  exact (ht.range_map_sub_of_reflected_law (fun n ↦ (herror n).aemeasurable)
    (hi.reflected_limit_law hZ hs hS hc)).tendstoInMeasure_iff_dual ℝ
      (fun n ↦ (herror n).aemeasurable) |>.2 hc

end ProbabilityTheory.iIndepFun
