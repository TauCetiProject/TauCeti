/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.TruncatedMoments
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.CentralLimitTheorem.SlowVariation
import TauCeti.Probability.Independence.IdenticallyDistributed

/-!
# The domain of attraction of the Gaussian law

Let `μ` be a law on `ℝ` that is not a point mass, with truncated second moment
`L₀ x = ∫_{[-x, x]} y² dμ` (`TauCeti.truncSecondMoment`). For `v ≠ 0`, normalized sums
`(S n - b n) / a n` of independent draws from `μ` converge in distribution to `N(m, v)`, for some
`a n > 0` and `b n`, iff `L₀` is slowly varying, that is, regularly varying with index `0`. Every
law with finite variance satisfies this condition, and so do some laws with infinite variance.

A point mass at `c ≠ 0` has a slowly varying `L₀`, but its normalized sums are constants, so the
condition that `μ` is not a point mass cannot be omitted. It is not needed for the necessity of
slow variation.

## Main results

* `TauCeti.isInDomainOfAttraction_gaussianReal_iff`: the characterization.

## Implementation notes

*Necessity.* Apply `TauCeti.IsInDomainOfAttraction.isRegularlyVarying_truncSecondMoment` at
index `2`.

*Sufficiency.* The truncated second moment `L` of the centred law is slowly varying as well.
Choose `a n → ∞` with `n L (a n) / (a n)² → v`
(`TauCeti.exists_tendsto_natCast_mul_truncSecondMoment_div_sq`), and apply the central limit theorem
under slow variation.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 6.18, p. 139.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Theorem IV.13, p. 90.
* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Theorem 16.28, p. 387.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal NNReal

namespace TauCeti

/-- **The domain of attraction of the Gaussian law** (Lévy, Feller, Khintchine). A law on `ℝ` that
is not a point mass lies in the domain of attraction of `N(m, v)`, `v ≠ 0`, iff its truncated
second moment is slowly varying. -/
theorem isInDomainOfAttraction_gaussianReal_iff {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : ¬ IsDegenerate μ) {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    IsInDomainOfAttraction μ (gaussianReal m v) ↔ IsRegularlyVarying 0 (truncSecondMoment μ) := by
  refine ⟨fun h ↦ ?_, fun hL ↦ ?_⟩
  · simpa only [sub_self] using
      h.isRegularlyVarying_truncSecondMoment (isStableLawWithIndex_two_gaussianReal m hv)
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hident i := hiid.identDistrib i 0
  have hL' := isRegularlyVarying_truncSecondMoment_map_sub hμ hL (∫ y, y ∂μ)
  obtain ⟨a, ha0, ha, hav⟩ := exists_tendsto_natCast_mul_truncSecondMoment_div_sq hL' v.coe_nonneg
  have hint : ∫ ω : ℕ → ℝ, ω 0 ∂Measure.infinitePi (fun _ ↦ μ) = ∫ y, y ∂μ :=
    (hiid.hasLaw 0).integral_eq
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω ↦ ω 0 - ∫ y, y ∂μ) =
      μ.map (· - ∫ y, y ∂μ) :=
    ((hasLaw_map (X := (· - ∫ y, y ∂μ)) (by fun_prop)).fun_comp (hiid.hasLaw 0)).map_eq
  have hclt := hiid.iIndepFun.tendstoInDistribution_gaussianReal_of_truncSecondMoment hident
    (a := a) (v := v) (by rwa [hint, hmap]) ha (by rwa [hint, hmap])
  rw [hint] at hclt
  refine hiid.iIndepFun.isInDomainOfAttraction_of_tendstoInDistribution hiid.hasLaw
    (b := fun n ↦ n * ∫ y, y ∂μ - a n * m) (.of_forall ha0) ?_
  refine (hclt.continuous_comp (continuous_add_const m)).congr_map (fun n ↦ by fun_prop)
    aemeasurable_id (.of_forall fun n ↦ Measure.map_congr (.of_forall fun ω ↦ ?_)) ?_
  · have := (ha0 n).ne'
    simp only [Function.comp_apply]
    field_simp
    ring
  · rw [Function.comp_id, gaussianReal_map_add_const, zero_add, Measure.map_id]

end TauCeti
