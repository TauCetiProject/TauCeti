/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.IndependentSeries.UnitExpSquare
import TauCeti.Probability.IndependentSeries.ChaosMoments.Equivalence
import TauCeti.Probability.RandomSums.MomentBound.Rademacher

/-!
# Exponential square integrability of Rademacher series

The limit of a Rademacher series converging in any positive finite moment has every
exponential square moment. The target may be incomplete, and real signs may act on a
complex space through its underlying real vector space.

Moment convergence transfers to `L²`. The Rademacher law is bounded and admits the
hypercontractive multipliers `√(q - 1)` from the second to the `q`-th moment, so the general
criterion for unit series applies.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Theorem 6.4.4, pp. 36–37.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (partialSum)
open scoped ENNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure Ω} {a : ℕ → Ω → ℝ} {S : Ω → E}

/-- A Rademacher series converging in any positive finite moment has every exponential
square moment. There is no upper restriction on the rate `δ`. -/
theorem integrable_exp_mul_norm_sq_of_hasLaw_rademacherMeasure_of_tendsto_eLpNorm_partialSum_sub
    (hi : iIndepFun a μ)
    (ha : ∀ i, HasLaw (a i) TauCeti.Probability.rademacherMeasure μ)
    (x : ℕ → E) {p : ℝ} (hp : 0 < p)
    (h : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ a i ω • x i) n - S) (.ofReal p) μ) atTop (𝓝 0)) (δ : ℝ) :
    Integrable (fun ω ↦ Real.exp (δ * ‖S ω‖ ^ 2)) μ := by
  obtain ⟨-, h2⟩ :=
    hi.memLp_and_tendsto_eLpNorm_partialSum_sub_of_isUnitLaw_or_isStandardGaussianLaw ha
      (.inl Measure.isUnitLaw_rademacherMeasure) (ENNReal.ofReal_pos.2 hp).ne' h two_ne_zero
      ENNReal.ofNat_ne_top
  refine hi.integrable_exp_mul_norm_sq_of_momentBound_of_tendsto_eLpNorm_partialSum_sub ha
    (HasLaw.id.memLp_rademacherMeasure ∞) 1 (fun q hq ↦ ?_) x h2 δ
  have hb := TauCeti.momentBound_rademacherMeasure_sqrt (E := E) one_lt_two hq
  rw [ENNReal.ofReal_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, div_one] at hb
  rwa [one_mul]

end ProbabilityTheory.iIndepFun
