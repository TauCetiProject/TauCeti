/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# The tilted law of a weight sequence

For weights `w : ℕ → ℝ≥0∞` and `t ∈ [0, ∞]`, let `Φ(t) = ∑ w_k t^k`. The *tilted law*
`TauCeti.Probability.tiltedLaw w t` is the measure on `ℕ` with mass `w_k t^k / Φ(t)` at `k`. When
`0 < Φ(t) < ∞` it is a probability measure and an offspring law for Bienaymé–Galton–Watson (BGW)
trees. If additionally `0 < t < ∞`, then for sizes with positive conditioning probability its
size-conditioned BGW trees are the simply generated trees of `w` (Janson, Lemmas 4.1 and 4.2);
that identification needs simply generated laws and is not part of this file.

## Main definitions

* `TauCeti.Probability.tiltedLaw w t`: the law `k ↦ w_k t^k / Φ(t)`; it is the zero measure when
  `Φ(t)` is `0` or `∞`.
* `TauCeti.Probability.tiltedLaw_def`: the defining sum-of-Dirac-masses formula.
* `TauCeti.Probability.tiltedLaw_singleton`: the mass of the law at a singleton.

## Main results

* `TauCeti.Probability.isProbabilityMeasure_tiltedLaw`: for `0 < Φ(t) < ∞` it is a probability
  measure.
* `TauCeti.Probability.offspringMean_tiltedLaw`: its mean is the series
  `Ψ(t) = ∑ k w_k t^k / Φ(t)` in `[0, ∞]` (Janson, (3.6) and (4.9)). It may be `∞` when `Φ(t)` is
  finite, for instance for `w_k = (k + 1)⁻²` at `t = 1`, where no derivative of `Φ` exists.
* `TauCeti.Probability.tiltedLaw_eq_tilted`: for finite weights and `t > 0`, it is Mathlib's
  exponential tilt `Measure.tilted` of the weight measure `∑ w_k δ_k` by `k ↦ k log t`.
* `TauCeti.Probability.tiltedLaw_inv_factorial`: the weights `1/k!` tilted at `r` give the
  Poisson law of rate `r`.
* `TauCeti.Probability.tiltedLaw_poissonMeasure`: the Poisson law of rate `r` tilted at `t` is the
  Poisson law of rate `r t`.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, Probability Surveys 9 (2012), (3.6), Lemmas 4.1 and 4.2, pp. 7–11.
* Ported in part from random-trees-lean v1.0.1 (I. Kortchemski), modules
  `BGW.Probability.WeightedFinite` (laws of normalized weights) and
  `BGW.Probability.BridgeConvergence.TiltedA2` (exponentially tilted step laws).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Nat

namespace TauCeti.Probability

/-- The tilted law of the weights `w` at `t`: the measure on `ℕ` with mass `w_k t^k / Φ(t)` at
`k`, where `Φ(t) = ∑ w_j t^j`. It is the zero measure when `Φ(t)` is `0` or `∞`. -/
def tiltedLaw (w : ℕ → ℝ≥0∞) (t : ℝ≥0∞) : Measure ℕ :=
  Measure.sum fun k ↦ (w k * t ^ k / ∑' j, w j * t ^ j) • Measure.dirac k

/-- The defining formula of `tiltedLaw`. -/
theorem tiltedLaw_def (w : ℕ → ℝ≥0∞) (t : ℝ≥0∞) :
    tiltedLaw w t =
      Measure.sum fun k ↦ (w k * t ^ k / ∑' j, w j * t ^ j) • Measure.dirac k := (rfl)

/-- The mass of the tilted law at `k` is `w_k t^k / Φ(t)`. -/
@[simp]
theorem tiltedLaw_singleton (w : ℕ → ℝ≥0∞) (t : ℝ≥0∞) (k : ℕ) :
    tiltedLaw w t {k} = w k * t ^ k / ∑' j, w j * t ^ j := by
  rw [tiltedLaw_def, Measure.sum_smul_dirac_singleton]

/-- When `0 < Φ(t) < ∞`, the tilted law is a probability measure. -/
theorem isProbabilityMeasure_tiltedLaw (w : ℕ → ℝ≥0∞) {t : ℝ≥0∞}
    (hΦ : ∑' k, w k * t ^ k ≠ 0) (hΦ' : ∑' k, w k * t ^ k ≠ ∞) :
    IsProbabilityMeasure (tiltedLaw w t) := by
  apply HasSum.isProbabilityMeasure_sum_dirac_ennreal
  apply CompleteLattice.summable.hasSum_iff.2
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ENNReal.mul_inv_cancel hΦ hΦ']

/-- The mean of the tilted law is the series `Ψ(t) = ∑ k w_k t^k / Φ(t)` in `[0, ∞]`. It needs no
hypothesis, and may be `∞` while `Φ(t)` is finite. -/
theorem offspringMean_tiltedLaw (w : ℕ → ℝ≥0∞) (t : ℝ≥0∞) :
    (tiltedLaw w t).offspringMean = (∑' k, k * w k * t ^ k) / ∑' k, w k * t ^ k := by
  rw [Measure.offspringMean_eq_tsum]
  simp only [tiltedLaw_singleton, div_eq_mul_inv, ← mul_assoc]
  rw [ENNReal.tsum_mul_right]

/-- For finite weights and `t > 0`, the tilted law is Mathlib's exponential tilt of the weight
measure `∑ w_k δ_k` by `k ↦ k log t`. When `Φ(t) = ∞` both sides are the zero measure. -/
theorem tiltedLaw_eq_tilted (w : ℕ → ℝ≥0) {t : ℝ} (ht : 0 < t) :
    tiltedLaw (fun k ↦ w k) (ENNReal.ofReal t) =
      (Measure.sum fun k ↦ (w k : ℝ≥0∞) • Measure.dirac k).tilted
        fun k ↦ (k : ℝ) * Real.log t := by
  apply Measure.ext_of_singleton
  intro k
  rw [tiltedLaw_singleton, TauCeti.tilted_singleton, Measure.sum_smul_dirac_singleton]
  have hpow (j : ℕ) : Real.exp ((j : ℝ) * Real.log t) = t ^ j := by
    rw [Real.exp_natCast_mul, Real.exp_log ht]
  have hint : ∫ x, Real.exp ((x : ℝ) * Real.log t) ∂
      (Measure.sum fun k ↦ (w k : ℝ≥0∞) • Measure.dirac k) =
      ∑' k, (w k : ℝ) * t ^ k := by
    rw [integral_sum_dirac (fun _ ↦ ENNReal.coe_ne_top)]
    apply tsum_congr
    intro j
    simp only [ENNReal.coe_toReal, hpow, smul_eq_mul]
  have hofReal (j : ℕ) : ENNReal.ofReal ((w j : ℝ) * t ^ j) =
      (w j : ℝ≥0∞) * ENNReal.ofReal t ^ j := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_pow ht.le,
      ENNReal.ofReal_coe_nnreal]
  rw [hpow k, hint]
  by_cases hs : Summable fun j ↦ (w j : ℝ) * t ^ j
  · have hΦ : ∑' j, (w j : ℝ≥0∞) * ENNReal.ofReal t ^ j =
        ENNReal.ofReal (∑' j, (w j : ℝ) * t ^ j) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hs]
      exact tsum_congr fun j ↦ (hofReal j).symm
    rw [hΦ]
    by_cases hzero : ∑' j, (w j : ℝ) * t ^ j = 0
    · have hk : (w k : ℝ≥0∞) * ENNReal.ofReal t ^ k = 0 := by
        apply tsum_eq_zero_iff.mp ?_ k
        rw [hΦ, hzero, ENNReal.ofReal_zero]
      rw [hk, hzero]
      simp
    · have hpos : 0 < ∑' j, (w j : ℝ) * t ^ j :=
        lt_of_le_of_ne (tsum_nonneg fun j ↦ by positivity) (Ne.symm hzero)
      rw [← hofReal k, ← ENNReal.ofReal_div_of_pos hpos, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
  · let f : ℕ → ℝ≥0 := fun j ↦ w j * Real.toNNReal t ^ j
    have hs' : ¬Summable fun j ↦ (f j : ℝ) := by
      simpa [f, Real.coe_toNNReal _ ht.le] using hs
    have htop : ∑' j, (f j : ℝ≥0∞) = ∞ :=
      ENNReal.tsum_coe_eq_top_iff_not_summable_coe.mpr hs'
    have hΦ : ∑' j, (w j : ℝ≥0∞) * ENNReal.ofReal t ^ j = ∞ := by
      simpa [f, ← ENNReal.ofNNReal_toNNReal, ENNReal.coe_mul, ENNReal.coe_pow] using htop
    rw [hΦ, tsum_eq_zero_of_not_summable hs]
    simp

/-- The weights `1/k!` tilted at `r` give the Poisson law of rate `r`, since `Φ(r) = e^r`. At
`r = 0` both sides are the point mass at `0`. -/
theorem tiltedLaw_inv_factorial (r : ℝ≥0) :
    tiltedLaw (fun k ↦ ((k ! : ℝ≥0∞))⁻¹) r = poissonMeasure r := by
  have hterm (k : ℕ) : ((k ! : ℝ≥0∞))⁻¹ * (r : ℝ≥0∞) ^ k =
      ENNReal.ofReal ((r : ℝ) ^ k / (k ! : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity)]
    simp only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
    rw [div_eq_mul_inv, mul_comm]
  have hsum : Summable fun k : ℕ ↦ (r : ℝ) ^ k / (k ! : ℝ) :=
    (NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).summable
  have hΦ : ∑' k, ((k ! : ℝ≥0∞))⁻¹ * (r : ℝ≥0∞) ^ k =
      ENNReal.ofReal (Real.exp (r : ℝ)) := by
    calc
      ∑' k, ((k ! : ℝ≥0∞))⁻¹ * (r : ℝ≥0∞) ^ k =
          ∑' k, ENNReal.ofReal ((r : ℝ) ^ k / (k ! : ℝ)) := tsum_congr hterm
      _ = ENNReal.ofReal (∑' k, (r : ℝ) ^ k / (k ! : ℝ)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum).symm
      _ = ENNReal.ofReal (Real.exp (r : ℝ)) := by
        rw [(NormedSpace.expSeries_div_hasSum_exp (r : ℝ)).tsum_eq, Real.exp_eq_exp_ℝ]
  apply Measure.ext_of_singleton
  intro k
  rw [tiltedLaw_singleton, hΦ, poissonMeasure_singleton, hterm k,
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
  congr 1
  rw [Real.exp_neg]
  ring

/-- **Tilting a Poisson law scales its rate.** The masses of the Poisson law of rate `r` tilted at
`t` give the Poisson law of rate `r t`. At `t = 0` both sides are the point mass at `0`. -/
theorem tiltedLaw_poissonMeasure (r t : ℝ≥0) :
    tiltedLaw (fun k ↦ poissonMeasure r {k}) t = poissonMeasure (r * t) := by
  -- the weights are `e^(-r)` times those of `tiltedLaw_inv_factorial` at `r t`
  have hterm (k : ℕ) : poissonMeasure r {k} * (t : ℝ≥0∞) ^ k =
      ENNReal.ofReal (Real.exp (-r)) * (((k ! : ℝ≥0∞))⁻¹ * ((r * t : ℝ≥0) : ℝ≥0∞) ^ k) := by
    rw [poissonMeasure_singleton, ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_pow (by positivity)]
    simp only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast, ENNReal.coe_mul, div_eq_mul_inv]
    ring
  rw [← tiltedLaw_inv_factorial (r * t)]
  refine Measure.ext_of_singleton fun k ↦ ?_
  simp only [tiltedLaw_singleton, hterm, ENNReal.tsum_mul_left]
  exact ENNReal.mul_div_mul_left _ _ (by simpa using Real.exp_pos _) ENNReal.ofReal_ne_top

end TauCeti.Probability
