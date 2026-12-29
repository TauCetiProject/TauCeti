/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.CovarianceBilin
public import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Basic
import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Positive

/-!
# The trace of the covariance operator of a law

Mathlib's `ProbabilityTheory.covarianceOperator ν` is the uncentered covariance operator of a
measure `ν` on a real Hilbert space, and is `0` if the second moment of `ν` is infinite. For the law
`ν = μ.map Y` of a random element `Y`, this file gives the covariance identity
`⟪C x, y⟫ = ∫ ⟪x, Y⟫ ⟪y, Y⟫ dμ` and the trace `∫ ‖Y‖² dμ` of `C`. The measure `μ` need not be finite
and the Hilbert space need not be separable; `Y` is almost everywhere strongly measurable. If the
second moment of `Y` is infinite, both sides of the trace formula are `0` by convention.

## Main results

* `TauCeti.covarianceOperator_map_inner`: the covariance identity.
* `TauCeti.covarianceOperator_map_of_not_memLp`: the covariance operator is `0` if the second moment
  of `Y` is infinite.
* `TauCeti.hasSum_inner_covarianceOperator_map`: the diagonal of `C` in a Hilbert basis sums to
  `∫ ‖Y‖² dμ`.
* `TauCeti.nuclearENorm_covarianceOperator_map`: the trace norm of `C` is `∫ ‖Y‖² dμ`.

## References

* T. Hsing, R. Eubank, *Theoretical Foundations of Functional Data Analysis, with an Introduction
  to Linear Operators*, Wiley, 2015, Theorem 7.2.5, pp. 180–181.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → H}

/-- **The covariance identity** for the uncentered covariance operator of the law of a square
integrable random element `Y`: its bilinear form is `∫ ⟪x, Y⟫ ⟪y, Y⟫ dμ`. -/
theorem covarianceOperator_map_inner (hY : MemLp Y 2 μ) (x y : H) :
    ⟪covarianceOperator (μ.map Y) x, y⟫ = ∫ ω, ⟪x, Y ω⟫ * ⟪y, Y ω⟫ ∂μ := by
  have hm := hY.aestronglyMeasurable
  rw [covarianceOperator_inner
      ((memLp_map_measure_iff hm.aestronglyMeasurable_id_map hm.aemeasurable).2 hY),
    integral_map hm.aemeasurable (by fun_prop)]

/-- The uncentered covariance operator of the law of a random element with infinite second moment
is `0`. -/
theorem covarianceOperator_map_of_not_memLp (hm : AEStronglyMeasurable Y μ) (hY : ¬ MemLp Y 2 μ) :
    covarianceOperator (μ.map Y) = 0 :=
  covarianceOperator_of_not_memLp fun h ↦
    hY ((memLp_map_measure_iff hm.aestronglyMeasurable_id_map hm.aemeasurable).1 h)

/-- The diagonal of the uncentered covariance operator of the law of `Y` sums to `∫ ‖Y‖² dμ` in
every Hilbert basis. When the second moment of `Y` is infinite, both sides are `0` by convention. -/
theorem hasSum_inner_covarianceOperator_map (hm : AEStronglyMeasurable Y μ) {ι : Type*}
    (b : HilbertBasis ι ℝ H) :
    HasSum (fun i ↦ ⟪covarianceOperator (μ.map Y) (b i), b i⟫) (∫ ω, ‖Y ω‖ ^ 2 ∂μ) := by
  by_cases h2 : MemLp Y 2 μ
  swap
  · have hint : ¬ Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ :=
      fun h ↦ h2 ((memLp_two_iff_integrable_sq_norm hm).2 h)
    simp [covarianceOperator_map_of_not_memLp hm h2, integral_undef hint]
  -- Almost surely `Y` lies in the closure of a countable set `c`, hence is orthogonal to `b i` for
  -- all `i` outside a countable set `I`.
  obtain ⟨t, ⟨c, hc, htc⟩, ht⟩ := (aestronglyMeasurable_iff_aemeasurable_separable.1 hm).2
  let I : Set ι := ⋃ z ∈ c, Function.support fun i ↦ ⟪b i, z⟫
  have : Countable I :=
    (hc.biUnion fun z _ ↦ b.orthonormal.countable_support_inner_left z).to_subtype
  have hI : ∀ᵐ ω ∂μ, ∀ i ∉ I, ⟪b i, Y ω⟫ = 0 := by
    filter_upwards [ht] with ω hω i hi
    refine closure_minimal (fun z hz ↦ ?_) (isClosed_eq (by fun_prop) continuous_const) (htc hω)
    simpa using fun h ↦ hi (Set.mem_biUnion hz h)
  simp_rw [covarianceOperator_map_inner h2, ← sq]
  -- Outside `I` the terms vanish; on `I`, integrate Parseval's identity term by term.
  refine (hasSum_subtype_iff_of_support_subset (s := I) fun i hi ↦ ?_).1 ?_
  · by_contra hiI
    refine hi (integral_eq_zero_of_ae ?_)
    filter_upwards [hI] with ω hω
    simp [hω i hiI]
  have hpars : ∀ᵐ ω ∂μ, HasSum (fun i : I ↦ ⟪b i, Y ω⟫ ^ 2) (‖Y ω‖ ^ 2) := by
    filter_upwards [hI] with ω hω
    refine (hasSum_subtype_iff_of_support_subset (f := fun i ↦ ⟪b i, Y ω⟫ ^ 2) fun i hi ↦ ?_).2 ?_
    · by_contra hiI
      exact hi (by simp [hω i hiI])
    · simpa only [real_inner_comm (b _) (Y ω), ← sq, real_inner_self_eq_norm_sq] using
        b.hasSum_inner_mul_inner (Y ω) (Y ω)
  refine hasSum_integral_of_dominated_convergence (fun i ω ↦ ⟪b i, Y ω⟫ ^ 2)
    (fun i ↦ (h2.const_inner (b i)).aestronglyMeasurable.pow 2)
    (fun i ↦ .of_forall fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).le)
    (hpars.mono fun ω hω ↦ hω.summable) ?_ hpars
  exact h2.norm.integrable_sq.congr (hpars.mono fun ω hω ↦ hω.tsum_eq.symm)

/-- **The trace norm of the uncentered covariance operator** of the law of `Y` is `∫ ‖Y‖² dμ`. When
the second moment of `Y` is infinite, both sides are `0` by convention. -/
theorem nuclearENorm_covarianceOperator_map (hm : AEStronglyMeasurable Y μ) :
    (covarianceOperator (μ.map Y)).nuclearENorm = ENNReal.ofReal (∫ ω, ‖Y ω‖ ^ 2 ∂μ) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℝ H
  have hC : (covarianceOperator (μ.map Y)).IsPositive := isPositive_covarianceOperator
  have hsum := hasSum_inner_covarianceOperator_map hm b
  simp_rw [hC.nuclearENorm_eq_tsum_inner b, RCLike.re_to_real]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hC.inner_nonneg_left _) hsum.summable, hsum.tsum_eq]

end TauCeti
