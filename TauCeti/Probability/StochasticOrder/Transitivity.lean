/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Probability.StochasticOrder.HazardRate

/-!
# Transitivity of the likelihood ratio order

The likelihood ratio order `TauCeti.LikelihoodRatioLE μ ν` (`μ(t) ν(s) ≤ μ(s) ν(t)` for measurable
`s` lying below `t`) is not transitive in general: through the zero measure, `δ_1 ≤lr 0` and
`0 ≤lr δ_0` hold, but `δ_1 ≤lr δ_0` fails. This file shows that it is transitive through a finite
middle law `ν` as soon as one of the outer laws is absolutely continuous with respect to `ν`. In
terms of densities with respect to a common reference measure, `μ ≤lr ν ≤lr ρ` implies
`μ ≤lr ρ` whenever the density of `ρ` vanishes almost everywhere where that of `ν` does, for
instance when the densities of `ν` and `ρ` are positive on a common interval and vanish outside
it.

The hazard rate, reversed hazard rate and mean residual life orders are transitive through a
middle law with positive survival (respectively distribution) function:
`TauCeti.HazardRateLE.trans`, `TauCeti.ReversedHazardRateLE.trans` and
`TauCeti.MeanResidualLifeLE.trans`.

## Main results

* `TauCeti.LikelihoodRatioLE.trans`: `μ ≤lr ν` and `ν ≤lr ρ` imply `μ ≤lr ρ` for finite `ν`
  with `μ ≪ ν` or `ρ ≪ ν`.
* `TauCeti.LikelihoodRatioLE.trans_withDensity`: the same for `ν = λ.withDensity g` and
  `ρ = λ.withDensity h`, where `h` vanishes almost everywhere where `g` does.

## Implementation notes

For `s` lying below `t`, multiplying `μ(t) ν(s) ≤ μ(s) ν(t)` and `ν(t) ρ(s) ≤ ν(s) ρ(t)` gives
`ν(s) ν(t) μ(t) ρ(s) ≤ ν(s) ν(t) μ(s) ρ(t)`, so the claim follows when `ν(s) ν(t) ≠ 0`. If exactly
one of `ν(s)`, `ν(t)` vanishes, one of the two inequalities forces `ρ(s) = 0` or `μ(t) = 0`; only
when both vanish is absolute continuity used.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer Series in Statistics,
  Springer, 2007: (1.C.1)–(1.C.3), p. 42.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {μ ν ρ : Measure ℝ}

/-- **Transitivity of the likelihood ratio order** through a finite middle law `ν`, when `μ ≪ ν`
or `ρ ≪ ν`. Absolute continuity cannot be dropped: `δ_1 ≤lr 0 ≤lr δ_0`, but not `δ_1 ≤lr δ_0`;
neither can finiteness: the same holds with `∞ • δ_0` in place of `0`, and `δ_0 ≪ ∞ • δ_0`. -/
theorem LikelihoodRatioLE.trans [IsFiniteMeasure ν] (h₁ : LikelihoodRatioLE μ ν)
    (h₂ : LikelihoodRatioLE ν ρ) (hν : μ ≪ ν ∨ ρ ≪ ν) : LikelihoodRatioLE μ ρ := by
  rw [likelihoodRatioLE_def]
  intro s t hs ht hst
  have e₁ := likelihoodRatioLE_def.1 h₁ s t hs ht hst
  have e₂ := likelihoodRatioLE_def.1 h₂ s t hs ht hst
  have hμt : 0 ≤ μ.real t := measureReal_nonneg
  have hμs : 0 ≤ μ.real s := measureReal_nonneg
  have hρt : 0 ≤ ρ.real t := measureReal_nonneg
  have hρs : 0 ≤ ρ.real s := measureReal_nonneg
  have hνt : 0 ≤ ν.real t := measureReal_nonneg
  have hνs : 0 ≤ ν.real s := measureReal_nonneg
  rcases hνs.eq_or_lt with hνs0 | hνs0 <;> rcases hνt.eq_or_lt with hνt0 | hνt0
  · -- `ν(s) = ν(t) = 0`: absolute continuity makes `ρ(s)` or `μ(t)` vanish.
    have hs0 : ν s = 0 := (measureReal_eq_zero_iff (measure_ne_top ν s)).1 hνs0.symm
    have ht0 : ν t = 0 := (measureReal_eq_zero_iff (measure_ne_top ν t)).1 hνt0.symm
    rcases hν with hμν | hρν
    · rw [measureReal_def, hμν ht0, ENNReal.toReal_zero, zero_mul]
      positivity
    · rw [measureReal_def ρ s, hρν hs0, ENNReal.toReal_zero, mul_zero]
      positivity
  · -- `ν(s) = 0 < ν(t)`: then `ρ(s) = 0` by `ν ≤lr ρ`.
    have : ρ.real s = 0 := by nlinarith
    rw [this, mul_zero]
    positivity
  · -- `ν(t) = 0 < ν(s)`: then `μ(t) = 0` by `μ ≤lr ν`.
    have : μ.real t = 0 := by nlinarith
    rw [this, zero_mul]
    positivity
  · refine le_of_mul_le_mul_left ?_ (mul_pos hνs0 hνt0)
    nlinarith [mul_le_mul e₁ e₂ (mul_nonneg hνt hρs) (mul_nonneg hμs hνt)]

/-- A measure with density `h` is absolutely continuous with respect to the measure with density
`g` when `h` vanishes almost everywhere where `g` does. -/
private theorem withDensity_absolutelyContinuous_withDensity {l : Measure ℝ} {g h : ℝ → ENNReal}
    (hg : AEMeasurable g l) (hgh : ∀ᵐ x ∂l, g x = 0 → h x = 0) :
    l.withDensity h ≪ l.withDensity g := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hgs ↦ ?_
  rw [withDensity_apply _ hs, setLIntegral_eq_zero_iff' hs hg.restrict] at hgs
  rw [withDensity_apply _ hs]
  refine (lintegral_congr_ae ((ae_restrict_iff' hs).2 ?_)).trans lintegral_zero
  filter_upwards [hgs, hgh] with x hx hx' hxs using hx' (hx hxs)

/-- **Transitivity of the likelihood ratio order for laws with densities.** If `ν` and `ρ` have
densities `g` and `h` with respect to a common measure `λ`, `ν` is finite and `h` vanishes
`λ`-almost everywhere where `g` does (for instance, `g` and `h` are positive on a common interval
and vanish outside it), then `μ ≤lr ν` and `ν ≤lr ρ` imply `μ ≤lr ρ`. -/
theorem LikelihoodRatioLE.trans_withDensity [IsFiniteMeasure ν] {l : Measure ℝ}
    {g h : ℝ → ENNReal} (h₁ : LikelihoodRatioLE μ ν) (h₂ : LikelihoodRatioLE ν ρ)
    (hg : AEMeasurable g l) (hν : ν = l.withDensity g) (hρ : ρ = l.withDensity h)
    (hgh : ∀ᵐ x ∂l, g x = 0 → h x = 0) : LikelihoodRatioLE μ ρ :=
  h₁.trans h₂ <| Or.inr <| hν ▸ hρ ▸ withDensity_absolutelyContinuous_withDensity hg hgh

end TauCeti
