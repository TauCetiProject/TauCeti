/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Hazard
public import TauCeti.Probability.StochasticOrder.HazardRate

/-!
# The hazard rate order for laws with densities

For laws `μ, ν` on `ℝ` with Lebesgue densities `f, g`, the hazard rates are `f / (1 - cdf μ)` and
`g / (1 - cdf ν)`. This file shows that a pointwise comparison of the hazard rates gives the hazard
rate order `μ ≤hr ν`: the larger hazard rate belongs to the smaller law.

## Main results

* `TauCeti.hazardRateLE_of_hazard_le`: if `ν` survives wherever `μ` does, and the hazard rate of `ν`
  is almost everywhere at most that of `μ` where `μ` survives, then `μ ≤hr ν`.

## Implementation notes

On an interval `[x, y]` where `μ` survives, both survival functions are reconstructed from their
hazard rates by `TauCeti.Probability.one_sub_cdf_eq_mul_exp_neg_integral`, so the ratio
`S_ν(y) / S_μ(y)` is `S_ν(x) / S_μ(x)` times the exponential of the integral of the difference of
the hazard rates over `[x, y]`, which is nonnegative. Where `μ` has no mass beyond `y`, the
inequality defining the order is trivial.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007: (1.B.2), p. 16.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- **A comparison of hazard rates gives the hazard rate order.** Let `μ, ν` have nonnegative
Lebesgue densities `f, g`. If `cdf ν t < 1` wherever `cdf μ t < 1`, and the hazard rates satisfy
`g t / (1 - cdf ν t) ≤ f t / (1 - cdf μ t)` for almost every `t` with `cdf μ t < 1`, then
`μ ≤hr ν`. -/
theorem hazardRateLE_of_hazard_le {f g : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun t ↦ ENNReal.ofReal (f t))
    (hν : ν = volume.withDensity fun t ↦ ENNReal.ofReal (g t)) (hfm : AEMeasurable f)
    (hgm : AEMeasurable g) (hf : 0 ≤ᵐ[volume] f) (hg : 0 ≤ᵐ[volume] g)
    (hsupp : ∀ t, cdf μ t < 1 → cdf ν t < 1)
    (hhaz : ∀ᵐ t, cdf μ t < 1 → g t / (1 - cdf ν t) ≤ f t / (1 - cdf μ t)) :
    HazardRateLE μ ν := by
  refine hazardRateLE_def.2 fun x y hxy ↦ ?_
  simp only [Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hνx : 0 ≤ 1 - cdf ν x := sub_nonneg.2 (cdf_le_one ν x)
  rcases (cdf_le_one μ y).eq_or_lt with hy | hy
  · rw [hy, sub_self, zero_mul]
    exact mul_nonneg (sub_nonneg.2 (cdf_le_one μ x)) (sub_nonneg.2 (cdf_le_one ν y))
  have hSμ : ∀ t ∈ uIcc x y, cdf μ t < 1 := fun t ht ↦
    (monotone_cdf μ (uIcc_of_le hxy ▸ ht).2).trans_lt hy
  have hSν : ∀ t ∈ uIcc x y, cdf ν t < 1 := fun t ht ↦ hsupp t (hSμ t ht)
  have hI : ∫ t in x..y, g t / (1 - cdf ν t) ≤ ∫ t in x..y, f t / (1 - cdf μ t) := by
    refine intervalIntegral.integral_mono_ae_restrict hxy
      (Probability.intervalIntegrable_div_one_sub_cdf_of_eq_withDensity hν hgm hg x y hSν)
      (Probability.intervalIntegrable_div_one_sub_cdf_of_eq_withDensity hμ hfm hf x y hSμ) ?_
    filter_upwards [ae_restrict_of_ae hhaz, ae_restrict_mem measurableSet_Icc] with t ht hmem
    exact ht (hSμ t (uIcc_of_le hxy ▸ hmem))
  rw [Probability.one_sub_cdf_eq_mul_exp_neg_integral
      (Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hμ hfm hf x y) hSμ
      ((Probability.ae_hasDerivAt_cdf_of_eq_withDensity hμ hfm hf).mono fun _ ht _ ↦ ht),
    Probability.one_sub_cdf_eq_mul_exp_neg_integral
      (Probability.absolutelyContinuousOnInterval_cdf_of_eq_withDensity hν hgm hg x y) hSν
      ((Probability.ae_hasDerivAt_cdf_of_eq_withDensity hν hgm hg).mono fun _ ht _ ↦ ht)]
  have hexp := Real.exp_le_exp.2 (neg_le_neg hI)
  have hprod : 0 ≤ (1 - cdf μ x) * (1 - cdf ν x) :=
    mul_nonneg (sub_nonneg.2 (cdf_le_one μ x)) hνx
  calc (1 - cdf μ x) * Real.exp (-∫ t in x..y, f t / (1 - cdf μ t)) * (1 - cdf ν x)
      = (1 - cdf μ x) * (1 - cdf ν x) * Real.exp (-∫ t in x..y, f t / (1 - cdf μ t)) := by ring
    _ ≤ (1 - cdf μ x) * (1 - cdf ν x) * Real.exp (-∫ t in x..y, g t / (1 - cdf ν t)) :=
      mul_le_mul_of_nonneg_left hexp hprod
    _ = (1 - cdf μ x) * ((1 - cdf ν x) * Real.exp (-∫ t in x..y, g t / (1 - cdf ν t))) := by
      ring

end TauCeti
