/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.IndependentSeries.ChaosMoments
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Probability.RandomSums.MomentBound.Rademacher

/-!
# From convergence in probability to moment convergence for sign series

For a series with independent real signs and fixed vector coefficients, convergence in
probability to a given limit implies convergence to it in every positive finite moment.
In particular, one can recover second moments of scalar tests without assuming any
integrability of their limits. The ambient normed space need not be complete or separable.

This is the case of fair signs in the criterion for coefficient laws,
`memLp_and_tendsto_eLpNorm_partialSum_sub_of_momentBound_of_tendstoInMeasure`, with Kahane's
inequality comparing the moments of orders `1` and `max 2 p`. The corresponding result for
Gaussian series is `memLp_and_tendsto_eLpNorm_partialSum_sub_of_isStandardGaussianLaw` in
`GaussianExpSquare/Bound.lean`.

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
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp S p μ ∧ Tendsto
      (fun n ↦ eLpNorm (partialSum (fun i ω ↦ ε i ω • x i) n - S) p μ) atTop (𝓝 0) := by
  have := hi.isProbabilityMeasure
  obtain ⟨K, hK⟩ := TauCeti.exists_momentBound_of_forall_ofReal (E := E)
    (fun hp hq ↦ ⟨_, TauCeti.momentBound_rademacherMeasure hp hq⟩) one_ne_zero
    (max_lt ENNReal.ofNat_lt_top hp.lt_top : max 2 p < ∞).ne
  obtain ⟨hS, ht⟩ :=
    hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_momentBound_of_tendstoInMeasure hε
      (HasLaw.id.memLp_rademacherMeasure 1) hK (lt_max_of_lt_left ENNReal.one_lt_two) hc
  exact ⟨hS.mono_exponent (le_max_right 2 p),
    tendsto_eLpNorm_zero_of_exponent_le (le_max_right 2 p) ht⟩

end ProbabilityTheory.iIndepFun
