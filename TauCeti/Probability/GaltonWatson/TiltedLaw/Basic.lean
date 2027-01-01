/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.Distributions.Poisson.Basic
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Distributions.Poisson.SizeBias

import TauCeti.Analysis.Analytic.ENNRealSeries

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

* `TauCeti.Probability.tiltedLaw_eq_zero_iff`: it is the zero measure exactly when `Φ(t)` is `0` or
  `∞`.
* `TauCeti.Probability.tiltedLaw_top_eq_tiltedLaw_one`: when `Φ(∞)` is finite, tilts at `∞` and `1`
  yield the same measure.
* `TauCeti.Probability.isProbabilityMeasure_tiltedLaw`,
  `TauCeti.Probability.isProbabilityMeasure_tiltedLaw_iff`: it is a probability measure exactly when
  `0 < Φ(t) < ∞`.
* `TauCeti.Probability.exists_tiltedLaw_singleton_eq_mul`: for a probability tilt, the singleton
  masses are the weights multiplied by the powers of the parameter and a finite nonzero constant.
* `TauCeti.Probability.tiltedLaw_eq_dirac`: when `w` charges only `m` and `0 < Φ(t) < ∞`, it is the
  point mass at `m`.
* `TauCeti.Probability.offspringMean_tiltedLaw`: its mean is the series
  `Ψ(t) = ∑ k w_k t^k / Φ(t)` in `[0, ∞]` (Janson, (3.6) and (4.9)). It may be `∞` when `Φ(t)` is
  finite, for instance for `w_k = (k + 1)⁻²` at `t = 1`, where no derivative of `Φ` exists.
* `TauCeti.Probability.offspringMean_tiltedLaw_le_one_iff`,
  `TauCeti.Probability.offspringMean_tiltedLaw_eq_one_iff`: the mean compared with one, in terms of
  `t² f'(t)`, where `f(t) = ∑ w_{k+1} t^k`.
* `TauCeti.Probability.offspringMean_tiltedLaw_zero`,
  `TauCeti.Probability.offspringMean_tiltedLaw_top`: its mean is zero at `t = 0` and at `t = ∞`.
* `TauCeti.Probability.ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero`: a nonzero mean
  forces `t ≠ 0` and `0 < Φ(t) < ∞`.
* `TauCeti.Probability.offspringMean_tiltedLaw_eq_natCast`: the mean is `m` when `w` charges only
  `m` and `0 < Φ(t) < ∞`.
* `TauCeti.Probability.tiltedLaw_eq_tilted`: for finite weights and `t > 0`, it is Mathlib's
  exponential tilt `Measure.tilted` of the weight measure `∑ w_k δ_k` by `k ↦ k log t`.
* `TauCeti.Probability.tiltedLaw_one_eq_geometricMeasure`: the constant weights `1` tilted at
  `1 - p` give the geometric law of parameter `p ≠ 0`.
* `TauCeti.Probability.tiltedLaw_inv_factorial`: the weights `1/k!` tilted at `r` give the
  Poisson law of rate `r`, and `TauCeti.Probability.offspringMean_tiltedLaw_inv_factorial`: its mean
  is `r`.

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

/-- The tilted law is the zero measure exactly when `Φ(t)` is `0` or `∞`. -/
theorem tiltedLaw_eq_zero_iff {w : ℕ → ℝ≥0∞} {t : ℝ≥0∞} :
    tiltedLaw w t = 0 ↔ ∑' k, w k * t ^ k = 0 ∨ ∑' k, w k * t ^ k = ∞ := by
  simp only [Measure.ext_iff_singleton, tiltedLaw_singleton, FunLike.coe_zero, Pi.zero_apply,
    ENNReal.div_eq_zero_iff, forall_or_right, tsum_eq_zero_iff]

/-- If the generating series is finite at `∞`, all positive-index weights vanish, so tilting at
`∞` gives the same measure as tilting at `1`. Both measures vanish when the weights vanish. -/
theorem tiltedLaw_top_eq_tiltedLaw_one {w : ℕ → ℝ≥0∞} (hΦ : ∑' k, w k * ∞ ^ k ≠ ∞) :
    tiltedLaw w ∞ = tiltedLaw w 1 := by
  have hterm (k : ℕ) : w k * ∞ ^ k = w k * (1 : ℝ≥0∞) ^ k := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have hw : w k = 0 := by
      by_contra hw
      exact ne_top_of_tsum_ne_top hΦ k (by rw [ENNReal.top_pow hk, ENNReal.mul_top hw])
    simp [hw]
  refine Measure.ext_of_singleton fun k ↦ ?_
  simp_rw [tiltedLaw_singleton, hterm]

/-- When `0 < Φ(t) < ∞`, the tilted law is a probability measure. -/
theorem isProbabilityMeasure_tiltedLaw (w : ℕ → ℝ≥0∞) {t : ℝ≥0∞}
    (hΦ : ∑' k, w k * t ^ k ≠ 0) (hΦ' : ∑' k, w k * t ^ k ≠ ∞) :
    IsProbabilityMeasure (tiltedLaw w t) := by
  apply HasSum.isProbabilityMeasure_sum_dirac_ennreal
  apply CompleteLattice.summable.hasSum_iff.2
  simp only [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ENNReal.mul_inv_cancel hΦ hΦ']

/-- The tilted law is a probability measure exactly when `0 < Φ(t) < ∞`. -/
theorem isProbabilityMeasure_tiltedLaw_iff {w : ℕ → ℝ≥0∞} {t : ℝ≥0∞} :
    IsProbabilityMeasure (tiltedLaw w t) ↔ ∑' k, w k * t ^ k ≠ 0 ∧ ∑' k, w k * t ^ k ≠ ∞ := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_tiltedLaw w h.1 h.2⟩
  rw [← not_or, ← tiltedLaw_eq_zero_iff]
  exact h.ne_zero

/-- If the tilted law of `w` at `t` is a probability measure, its singleton masses have the form
`c * t ^ k * w k` for a finite nonzero constant `c`. -/
theorem exists_tiltedLaw_singleton_eq_mul (w : ℕ → ℝ≥0∞) {t : ℝ≥0∞}
    (h : IsProbabilityMeasure (tiltedLaw w t)) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ (fun k ↦ tiltedLaw w t {k}) = fun k ↦ c * t ^ k * w k := by
  obtain ⟨hΦ₀, hΦ_ne_top⟩ := isProbabilityMeasure_tiltedLaw_iff.mp h
  refine ⟨(∑' k, w k * t ^ k)⁻¹, ENNReal.inv_ne_zero.mpr hΦ_ne_top,
    ENNReal.inv_ne_top.mpr hΦ₀, ?_⟩
  funext k
  rw [tiltedLaw_singleton, ENNReal.div_eq_inv_mul]
  ac_rfl

/-- When `w` charges no integer other than `m`, the tilted law at a parameter with `0 < Φ(t) < ∞`
is the point mass at `m`. -/
theorem tiltedLaw_eq_dirac {w : ℕ → ℝ≥0∞} {t : ℝ≥0∞} {m : ℕ} (h : ∀ k ≠ m, w k = 0)
    (hΦ : ∑' k, w k * t ^ k ≠ 0) (hΦ' : ∑' k, w k * t ^ k ≠ ∞) :
    tiltedLaw w t = Measure.dirac m := by
  have := isProbabilityMeasure_tiltedLaw w hΦ hΦ'
  have hsum : ∑' k, w k * t ^ k = w m * t ^ m := tsum_eq_single m fun k hk ↦ by simp [h k hk]
  refine Measure.eq_dirac_of_measure_singleton_eq_one ?_
  rw [tiltedLaw_singleton, ← hsum, ENNReal.div_self hΦ hΦ']

/-- The mean of the tilted law is the series `Ψ(t) = ∑ k w_k t^k / Φ(t)` in `[0, ∞]`. It needs no
hypothesis, and may be `∞` while `Φ(t)` is finite. -/
theorem offspringMean_tiltedLaw (w : ℕ → ℝ≥0∞) (t : ℝ≥0∞) :
    (tiltedLaw w t).offspringMean = (∑' k, k * w k * t ^ k) / ∑' k, w k * t ^ k := by
  rw [Measure.offspringMean_eq_tsum]
  simp only [tiltedLaw_singleton, div_eq_mul_inv, ← mul_assoc]
  rw [ENNReal.tsum_mul_right]

section CompareWithOne

variable {w : ℕ → ℝ≥0∞} {t : ℝ≥0∞}

/-- Let `Φ(t) < ∞`. The tilted law at `t` has mean at most one exactly when `t² f'(t) ≤ w_0`, where
`f'(t) = ∑ (k + 1) w_{k+2} t^k` is the derivative of `f(t) = ∑ w_{k+1} t^k`. -/
theorem offspringMean_tiltedLaw_le_one_iff (hΦ : ∑' k, w k * t ^ k ≠ ∞) :
    (tiltedLaw w t).offspringMean ≤ 1 ↔ t ^ 2 * ∑' k : ℕ, (k + 1) * w (k + 2) * t ^ k ≤ w 0 := by
  have hw : w 0 ≠ ∞ := ne_top_of_le_ne_top hΦ (ENNReal.apply_zero_le_tsum_mul_pow w t)
  rw [offspringMean_tiltedLaw, ENNReal.div_le_iff_le_mul (.inr ENNReal.one_ne_top)
    (.inr one_ne_zero), one_mul, ← ENNReal.add_le_add_iff_right hw,
    ENNReal.tsum_natCast_mul_mul_pow_add, ENNReal.add_le_add_iff_left hΦ]

/-- Let `0 < Φ(t) < ∞`. The tilted law at `t` has mean one exactly when `t² f'(t) = w_0`, where
`f'(t) = ∑ (k + 1) w_{k+2} t^k` is the derivative of `f(t) = ∑ w_{k+1} t^k`. When `Φ(t) = 0`, the
mean is zero although both sides of this equation vanish. -/
theorem offspringMean_tiltedLaw_eq_one_iff (hΦ : ∑' k, w k * t ^ k ≠ 0)
    (hΦ' : ∑' k, w k * t ^ k ≠ ∞) :
    (tiltedLaw w t).offspringMean = 1 ↔ t ^ 2 * ∑' k : ℕ, (k + 1) * w (k + 2) * t ^ k = w 0 := by
  have hw : w 0 ≠ ∞ := ne_top_of_le_ne_top hΦ' (ENNReal.apply_zero_le_tsum_mul_pow w t)
  rw [offspringMean_tiltedLaw, ENNReal.div_eq_one_iff hΦ hΦ', ← ENNReal.add_left_inj hw,
    ENNReal.tsum_natCast_mul_mul_pow_add, ENNReal.add_right_inj hΦ']

end CompareWithOne

section DegenerateParameters

variable {w : ℕ → ℝ≥0∞} {t : ℝ≥0∞}

/-- The tilted law at `0` has mean zero: it is the point mass at `0`, or the zero measure when
`w_0` is `0` or `∞`. -/
@[simp]
theorem offspringMean_tiltedLaw_zero (w : ℕ → ℝ≥0∞) : (tiltedLaw w 0).offspringMean = 0 := by
  have h (k : ℕ) : (k : ℝ≥0∞) * w k * 0 ^ k = 0 := by cases k <;> simp
  simp [offspringMean_tiltedLaw, h]

/-- The mean of the tilted law at `t` is zero when `w` charges no positive integer. -/
theorem offspringMean_tiltedLaw_eq_zero_of_forall_ne_zero_apply_eq_zero
    (h : ∀ k ≠ 0, w k = 0) (t : ℝ≥0∞) : (tiltedLaw w t).offspringMean = 0 := by
  have hk (k : ℕ) : (k : ℝ≥0∞) * w k * t ^ k = 0 := by
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · simp [h k hk]
  simp [offspringMean_tiltedLaw, hk]

/-- When `w` charges no integer other than `m`, the tilted law at a parameter with `0 < Φ(t) < ∞`
has mean `m`. -/
theorem offspringMean_tiltedLaw_eq_natCast {m : ℕ} (h : ∀ k ≠ m, w k = 0)
    (hΦ : ∑' k, w k * t ^ k ≠ 0) (hΦ' : ∑' k, w k * t ^ k ≠ ∞) :
    (tiltedLaw w t).offspringMean = m := by
  rw [tiltedLaw_eq_dirac h hΦ hΦ', Measure.offspringMean_dirac]

/-- Where `Φ(t) = ∞`, the tilted law is the zero measure and its mean is zero. -/
theorem offspringMean_tiltedLaw_eq_zero_of_tsum_eq_top (h : ∑' k, w k * t ^ k = ∞) :
    (tiltedLaw w t).offspringMean = 0 := by
  rw [offspringMean_tiltedLaw, h, ENNReal.div_top]

/-- The tilted law at `∞` has mean zero: either `w` charges no positive integer, or `Φ(∞) = ∞` and
the law is the zero measure. -/
@[simp]
theorem offspringMean_tiltedLaw_top (w : ℕ → ℝ≥0∞) : (tiltedLaw w ∞).offspringMean = 0 := by
  by_cases h : ∀ k ≠ 0, w k = 0
  · exact offspringMean_tiltedLaw_eq_zero_of_forall_ne_zero_apply_eq_zero h ∞
  · push Not at h
    obtain ⟨k, hk, hwk⟩ := h
    exact offspringMean_tiltedLaw_eq_zero_of_tsum_eq_top
      (tsum_eq_top_of_eq_top ⟨k, by simp [hk, hwk]⟩)

/-- A tilted law of nonzero mean has a parameter `t ≠ 0` with `0 < Φ(t) < ∞`; in particular it is
a probability measure. -/
theorem ne_zero_and_tsum_ne_of_offspringMean_tiltedLaw_ne_zero
    (h : (tiltedLaw w t).offspringMean ≠ 0) :
    t ≠ 0 ∧ ∑' k, w k * t ^ k ≠ 0 ∧ ∑' k, w k * t ^ k ≠ ∞ := by
  refine ⟨?_, fun h0 ↦ h ?_, fun htop ↦ h (offspringMean_tiltedLaw_eq_zero_of_tsum_eq_top htop)⟩
  · rintro rfl
    exact h (offspringMean_tiltedLaw_zero w)
  · have hk : ∀ k, w k * t ^ k = 0 := by simpa using h0
    simp [offspringMean_tiltedLaw, mul_assoc, hk]

end DegenerateParameters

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

/-- The constant weights `1` tilted at `t` have mass `t^k (1 - t)` at `k`. For `t ≥ 1` both sides
are zero. -/
theorem tiltedLaw_one_singleton (t : ℝ≥0∞) (k : ℕ) :
    tiltedLaw (fun _ ↦ 1) t {k} = t ^ k * (1 - t) := by
  simp [tiltedLaw_singleton, ENNReal.tsum_geometric, div_eq_mul_inv]

/-- The constant weights `1` tilted at `1 - p` give the geometric law of parameter `p ≠ 0`. -/
theorem tiltedLaw_one_eq_geometricMeasure {p : unitInterval} (hp : p ≠ 0) :
    tiltedLaw (fun _ ↦ 1) (ENNReal.ofReal (1 - p)) = geometricMeasure p := by
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 (unitInterval.le_one p)
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [tiltedLaw_one_singleton, geometricMeasure_singleton hp, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ hp1, sub_sub_cancel, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow hp1]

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

/-- The weights `1/k!` tilted at `r` have mean `r`. -/
theorem offspringMean_tiltedLaw_inv_factorial (r : ℝ≥0) :
    (tiltedLaw (fun k ↦ (k ! : ℝ≥0∞)⁻¹) r).offspringMean = r := by
  rw [tiltedLaw_inv_factorial, Measure.offspringMean_def, lintegral_natCast_poissonMeasure]

end TauCeti.Probability
