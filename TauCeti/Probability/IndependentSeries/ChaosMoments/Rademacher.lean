/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.IndependentSeries.ChaosMoments
import TauCeti.Probability.RandomSums.MomentBound.Rademacher

/-!
# From convergence in probability to moment convergence for sign series

For a series with independent real signs and fixed vector coefficients, convergence in
probability to a given limit implies convergence to it in every positive finite moment.
In particular, one can recover second moments of scalar tests without assuming any
integrability of their limits. The ambient normed space need not be complete or separable.

This is the case of fair signs in the criterion for symmetric coefficient laws,
`memLp_and_tendsto_eLpNorm_partialSum_sub_of_momentBound_of_tendstoInMeasure`.
Lévy's equivalence theorem gives almost sure boundedness of the partial sums. Kahane's inequality
compares their moments of orders `p` and `p + 1`, which bounds the moments of order `p`, and the
moment version of Itô–Nisio gives convergence.

This argument adapts the Gaussian series proofs in `GaussianExpSquare/Bound.lean`,
`iSup_eLpNorm_partialSum_lt_top_of_isStandardGaussianLaw` and
`memLp_and_tendsto_eLpNorm_partialSum_sub_of_isStandardGaussianLaw`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.4, Theorems 6.4.2–6.4.5.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum rademacherMeasure)
open scoped ENNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {ε : ℕ → Ω → ℝ} {x : ℕ → E} {S : Ω → E}

/-- **Moment convergence of a Rademacher series.** If the partial sums converge in
probability to `S`, then `S` belongs to every finite `Lᵖ` and the partial sums converge
to it in each of these spaces, including for exponents below one. -/
theorem memLp_and_tendsto_eLpNorm_partialSum_sub_of_tendstoInMeasure_rademacher
    (hi : iIndepFun ε μ) (hε : ∀ i, HasLaw (ε i) rademacherMeasure μ)
    (hc : TendstoInMeasure μ (partialSum fun i ω ↦ ε i ω • x i) atTop S)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ∞) :
    MemLp S p μ ∧ Tendsto
      (fun n ↦ eLpNorm (partialSum (fun i ω ↦ ε i ω • x i) n - S) p μ) atTop (𝓝 0) := by
  have hr := ENNReal.toReal_pos hp hp'
  have hb := TauCeti.momentBound_rademacherMeasure (E := E) hr (add_pos hr one_pos)
  rw [ENNReal.ofReal_toReal hp'] at hb
  exact hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_momentBound_of_tendstoInMeasure hε
    (HasLaw.id.memLp_rademacherMeasure p) hb hp
    ((ENNReal.lt_ofReal_iff_toReal_lt hp').2 (lt_add_one _)) hc

end ProbabilityTheory.iIndepFun
