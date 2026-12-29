/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.InfinitelyDivisible.Stable
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Basic.Real.Sign
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Sums of independent draws from a stable law

The sum of `n ≥ 1` independent draws from `ν = stableMeasure α β s m` has the law of
`n ^ (1 / α) Y + b n`, for `Y` of law `ν`. The centering constants are explicit. In terms of the
`S₁` location `μ` of `ν`, they are `b n = (n - n ^ (1 / α)) μ` for `α ≠ 1`; at `α = 1` they are
logarithmic, `b n = (2 / π) β s n log n`. This follows by comparing the `n`-th power of the
characteristic function of `ν` at `t` with its value at `n ^ (1 / α) t`.

## Main definitions

* `TauCeti.Probability.stableCentering`: the centering constants `b n` of `stableMeasure α β s m`.

## Main results

* `TauCeti.Probability.stableCentering_of_ne_one`, `TauCeti.Probability.stableCentering_one`: the
  two formulas for the centering constants.
* `TauCeti.Probability.stableCentering_one_eq_zero_iff`: for `α = 1` and `s > 0`, sums of `n ≥ 2`
  draws need no centering exactly when the skewness is `0`.
* `TauCeti.Probability.iidSumLaw_stableMeasure_eq_map`: the stability relation of
  `stableMeasure α β s m`, with these centering constants.
* `TauCeti.Probability.iidSumLaw_stableMeasure_eq_map_mul_iff`: for `0 < α ≤ 2` and `|β| ≤ 1`, the
  stability relation holds without centering exactly when the centering constant vanishes.
* `ProbabilityTheory.iIndepFun.hasLaw_finset_sum_sub_div_stableMeasure`: for independent random
  variables with law `stableMeasure α β s m`, the centered and normalized sum of `n ≥ 1` of them
  has the same law.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Chapter II.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

variable {α : ℝ}

/-- The centering constants of the stable law `ν = stableMeasure α β s m`: for `n ≥ 1` and valid
shape parameters, the sum of `n` independent draws from `ν` has the law of
`n ^ (1 / α) Y + stableCentering α β s m n`, for `Y` of law `ν`. Away from `α = 1` they are
`(n - n ^ (1 / α)) μ`, where `μ` is the `S₁` location of `ν`; for `α = 1` they are
`(2 / π) β s n log n`. -/
noncomputable def stableCentering (α β : ℝ) (s : ℝ≥0) (m : ℝ) (n : ℕ) : ℝ :=
  if α = 1 then 2 / Real.pi * β * s * (n * Real.log n)
  else (n - (n : ℝ) ^ α⁻¹) * stableS1Location α β s m

/-- The centering constants away from `α = 1`. -/
theorem stableCentering_of_ne_one (hα : α ≠ 1) (β : ℝ) (s : ℝ≥0) (m : ℝ) (n : ℕ) :
    stableCentering α β s m n = (n - (n : ℝ) ^ α⁻¹) * stableS1Location α β s m :=
  ite_eq_right hα

/-- The logarithmic centering constants at `α = 1`. They do not depend on the location. -/
theorem stableCentering_one (β : ℝ) (s : ℝ≥0) (m : ℝ) (n : ℕ) :
    stableCentering 1 β s m n = 2 / Real.pi * β * s * (n * Real.log n) :=
  ite_eq_left rfl

/-- At `α = 1`, a sum of `n ≥ 2` draws from a law of positive scale needs no centering exactly when
the skewness vanishes. -/
@[simp]
theorem stableCentering_one_eq_zero_iff {β : ℝ} {s : ℝ≥0} (hs : s ≠ 0) (m : ℝ) {n : ℕ}
    (hn : 1 < n) : stableCentering 1 β s m n = 0 ↔ β = 0 := by
  have hlog : Real.log n ≠ 0 := (Real.log_pos (Nat.one_lt_cast.2 hn)).ne'
  simp [stableCentering_one, Real.pi_ne_zero, hs, hlog, (zero_lt_one.trans hn).ne']

/-- One summand needs no centering. -/
@[simp]
theorem stableCentering_one_right (α β : ℝ) (s : ℝ≥0) (m : ℝ) :
    stableCentering α β s m 1 = 0 := by
  simp [stableCentering]

/-- The empty sum needs no centering. At the junk index `α = 0` the value is not `0` in general, as
`0 ^ (1 / 0) = 1`. -/
@[simp]
theorem stableCentering_zero_right (hα : α ≠ 0) (β : ℝ) (s : ℝ≥0) (m : ℝ) :
    stableCentering α β s m 0 = 0 := by
  simp [stableCentering, hα]

/-- At skewness and location zero the centering constants vanish, for every `α`, `s` and `n`. So for
`0 < α ≤ 2` and `s > 0`, the symmetric stable law `stableMeasure α 0 s 0` is strictly stable. -/
@[simp]
theorem stableCentering_zero_skew_zero_location (α : ℝ) (s : ℝ≥0) (n : ℕ) :
    stableCentering α 0 s 0 n = 0 := by
  rcases eq_or_ne α 1 with rfl | hα
  · simp [stableCentering_one]
  · simp [stableCentering_of_ne_one hα, stableS1Location_of_ne_one hα]

/-- **The stability relation with explicit centering.** The sum of `n ≥ 1` independent draws from
`stableMeasure α β s m` has the law of `n ^ (1 / α) Y + stableCentering α β s m n`, for `Y` of law
`stableMeasure α β s m`. For invalid shape parameters both sides are the zero measure. -/
theorem iidSumLaw_stableMeasure_eq_map (α β : ℝ) (s : ℝ≥0) (m : ℝ) {n : ℕ} (hn : 0 < n) :
    iidSumLaw (stableMeasure α β s m) n =
      (stableMeasure α β s m).map fun x ↦ (n : ℝ) ^ α⁻¹ * x + stableCentering α β s m n := by
  refine (iidSumLaw_eq_map_mul_add_iff_charFun _ n _ _).2 fun t ↦ ?_
  by_cases hv : α ∈ Set.Ioc 0 2 ∧ |β| ≤ 1
  swap
  · simp [stableMeasure_of_not_valid hv, hn.ne']
  obtain ⟨hα, hβ⟩ := hv
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [charFun_stableMeasure hα hβ, charFun_stableMeasure hα hβ, ← Complex.exp_natCast_mul,
    ← Complex.exp_add]
  congr 1
  rcases eq_or_ne α 1 with rfl | hα1
  · rw [stableCharacteristicExponent_add_location_eq_s1_one,
      stableCharacteristicExponent_add_location_eq_s1_one, stableCentering_one, inv_one,
      Real.rpow_one]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    rw [mul_left_comm (s : ℝ), abs_mul (n : ℝ), abs_mul (n : ℝ), Nat.abs_cast,
      Real.log_mul hn'.ne' (abs_ne_zero.2 ht)]
    push_cast
    ring
  · have hscale : |s * ((n : ℝ) ^ α⁻¹ * t)| ^ α = n * |s * t| ^ α := by
      rw [mul_left_comm, Real.abs_mul_rpow, abs_of_pos (Real.rpow_pos_of_pos hn' _),
        Real.rpow_inv_rpow hn'.le hα.1.ne']
    rw [stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα1 hα.1.ne',
      stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα1 hα.1.ne', hscale,
      Real.sign_mul_of_pos (Real.rpow_pos_of_pos hn' _) t, stableCentering_of_ne_one hα1]
    push_cast
    ring

/-- **Strict stability.** For `0 < α ≤ 2` and `|β| ≤ 1`, the sum of `n` independent draws from
`stableMeasure α β s m` has the law of `n ^ (1 / α) Y`, for `Y` of law `stableMeasure α β s m`,
exactly when the centering constant `stableCentering α β s m n` vanishes. For invalid shape
parameters both laws are the zero measure when `n ≥ 1`. -/
theorem iidSumLaw_stableMeasure_eq_map_mul_iff (hα : α ∈ Set.Ioc 0 2) {β : ℝ} (hβ : |β| ≤ 1)
    (s : ℝ≥0) (m : ℝ) (n : ℕ) :
    (iidSumLaw (stableMeasure α β s m) n =
      (stableMeasure α β s m).map fun x ↦ (n : ℝ) ^ α⁻¹ * x) ↔ stableCentering α β s m n = 0 := by
  have := isProbabilityMeasure_stableMeasure hα hβ s m
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [hα.1.ne', Measure.map_const]
  rw [iidSumLaw_stableMeasure_eq_map α β s m hn]
  refine ⟨fun h ↦ Measure.eq_of_map_add_const_eq
    ((stableMeasure α β s m).map fun x ↦ (n : ℝ) ^ α⁻¹ * x) ?_, fun h ↦ by simp [h]⟩
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, add_zero] using h

/-- **Normalized sums of stable variables are stable.** If the `X i` are independent with law
`ν = stableMeasure α β s m`, then for a nonempty finite set `t` of `n` indices
`(∑ i ∈ t, X i - stableCentering α β s m n) / n ^ (1 / α)` has law `ν`. -/
theorem _root_.ProbabilityTheory.iIndepFun.hasLaw_finset_sum_sub_div_stableMeasure {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {X : ι → Ω → ℝ} {β : ℝ} {s : ℝ≥0} {m : ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (stableMeasure α β s m) P)
    {t : Finset ι} (ht : t.Nonempty) :
    HasLaw (fun ω ↦ (∑ i ∈ t, X i ω - stableCentering α β s m t.card) / (t.card : ℝ) ^ α⁻¹)
      (stableMeasure α β s m) P := by
  have ha : (t.card : ℝ) ^ α⁻¹ ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.2 ht.card_pos) _).ne'
  have hsum := hindep.hasLaw_finset_sum_convolutionPower hlaw t
  rw [← iidSumLaw_eq_convolutionPower, iidSumLaw_stableMeasure_eq_map α β s m ht.card_pos] at hsum
  have hnorm : HasLaw (fun y ↦ (y - stableCentering α β s m t.card) / (t.card : ℝ) ^ α⁻¹)
      (stableMeasure α β s m) ((stableMeasure α β s m).map fun x ↦
        (t.card : ℝ) ^ α⁻¹ * x + stableCentering α β s m t.card) := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def, ha]
  simpa only [Finset.sum_apply] using hnorm.fun_comp hsum

end TauCeti.Probability
