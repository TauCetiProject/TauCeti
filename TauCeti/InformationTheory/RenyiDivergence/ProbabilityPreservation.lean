/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.RenyiDivergence.Basic

/-!
# From a Rényi bound to probabilities of events

A finite Rényi divergence of order `α > 1` of `P` from `Q` controls the probability under `P` of
every event by its probability under `Q`:
`P(A) ≤ (exp (D_α(P ‖ Q)) Q(A))^((α-1)/α)` (*probability preservation*; at `α = 1` the inequality
holds but only says `P(A) ≤ 1`). It follows that for `α > 1` a bound `D_α(P ‖ Q) ≤ ρ` gives, for
every `δ > 0`, the inequality
`P(A) ≤ exp (ρ + log (1/δ) / (α - 1)) Q(A) + δ`, which has the form of the inequality of
`(ε, δ)`-differential privacy.

## Main results

* `TauCeti.measure_le_exp_renyiDiv_mul_rpow`: probability preservation.
* `TauCeti.measureReal_le_max_of_renyiDiv_le`: if `D_α(P ‖ Q) ≤ ρ`, then
  `P(A) ≤ max (exp (ρ + log (1/δ) / (α - 1)) Q(A)) δ`.
* `TauCeti.measureReal_le_of_renyiDiv_le`: the same bound with the sum in place of the maximum.

## References

* I. Mironov, *Rényi differential privacy*, CSF 2017, arXiv:1702.07476, version 3: Proposition 10,
  p. 13, and Proposition 3, p. 5.
-/

public section

open MeasureTheory Real
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {α : ℝ}

/-- **Probability preservation** (Mironov, Proposition 10): for probability measures, an order
`α ≥ 1` with `D_α(P ‖ Q) < ∞` and every set `A`,
`P(A) ≤ (exp (D_α(P ‖ Q)) Q(A))^((α-1)/α)`. -/
theorem measure_le_exp_renyiDiv_mul_rpow (hα : 1 ≤ α) (h : renyiDiv α P Q ≠ ∞) (A : Set X) :
    P A ≤ (ENNReal.ofReal (exp (renyiDiv α P Q).toReal) * Q A) ^ ((α - 1) / α) := by
  rcases hα.eq_or_lt with rfl | hα
  · simpa using prob_le_one
  have hPQ : P ≪ Q := by
    by_contra hPQ
    exact h (renyiDiv_eq_top_of_not_absolutelyContinuous hα hPQ)
  refine (measure_le_hellingerIntegral_rpow_mul_rpow hα.le hPQ A).trans_eq ?_
  have hα₀ : 0 < α := zero_lt_one.trans hα
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_nonneg (sub_nonneg.2 hα.le) hα₀.le),
    hellingerIntegral_eq_ofReal_exp hα₀.le h, ENNReal.ofReal_rpow_of_pos (exp_pos _),
    ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, ← exp_mul]
  congr 3
  ring

/-- If `α > 1`, `ρ ≥ 0`, `D_α(P ‖ Q) ≤ ρ` and `δ > 0`, then every set `A` satisfies
`P(A) ≤ max (exp (ρ + log (1/δ) / (α - 1)) Q(A)) δ` (the two cases of the proof of Mironov,
Proposition 3). -/
theorem measureReal_le_max_of_renyiDiv_le (hα : 1 < α) {ρ : ℝ≥0} (hρ : renyiDiv α P Q ≤ ρ)
    {δ : ℝ} (hδ : 0 < δ) (A : Set X) :
    P.real A ≤ max (exp (ρ + log (1 / δ) / (α - 1)) * Q.real A) δ := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα₁ : 0 < α - 1 := sub_pos.2 hα
  have hfin : renyiDiv α P Q ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hρ
  have hD : (renyiDiv α P Q).toReal ≤ ρ := ENNReal.toReal_mono ENNReal.coe_ne_top hρ
  set s : ℝ := exp ρ * Q.real A with hs
  have hs₀ : 0 ≤ s := by positivity
  have hP : P.real A ≤ s ^ ((α - 1) / α) := by
    have h := ENNReal.toReal_mono
      (ENNReal.rpow_ne_top_of_nonneg (div_nonneg hα₁.le hα₀.le)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top Q A)))
      (measure_le_exp_renyiDiv_mul_rpow hα.le hfin A)
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (exp_pos _).le] at h
    refine h.trans (rpow_le_rpow (by positivity) ?_ (div_nonneg hα₁.le hα₀.le))
    exact mul_le_mul_of_nonneg_right (exp_le_exp.2 hD) measureReal_nonneg
  -- Compare `s = e^ρ Q(A)` with the threshold `δ^(α/(α-1))`.
  rcases le_or_gt s (δ ^ (α / (α - 1))) with hsδ | hsδ
  · refine le_max_of_le_right (hP.trans ?_)
    refine (rpow_le_rpow hs₀ hsδ (div_nonneg hα₁.le hα₀.le)).trans_eq ?_
    rw [← rpow_mul hδ.le, div_mul_div_cancel₀ hα₁.ne', div_self hα₀.ne', rpow_one]
  · refine le_max_of_le_left (hP.trans ?_)
    have hsplit : (α - 1) / α = 1 + -α⁻¹ := by field_simp; ring
    have hexp : (δ ^ (α / (α - 1))) ^ (-α⁻¹) = exp (log (1 / δ) / (α - 1)) := by
      rw [← rpow_mul hδ.le, rpow_def_of_pos hδ, one_div, log_inv]
      congr 1
      field_simp
    calc s ^ ((α - 1) / α) = s * s ^ (-α⁻¹) := by
          rw [hsplit, rpow_add ((rpow_pos_of_pos hδ _).trans hsδ), rpow_one]
      _ ≤ s * exp (log (1 / δ) / (α - 1)) := by
          rw [← hexp]
          exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (rpow_pos_of_pos hδ _) hsδ.le
            (neg_nonpos.2 (inv_nonneg.2 hα₀.le))) hs₀
      _ = exp (ρ + log (1 / δ) / (α - 1)) * Q.real A := by rw [hs, exp_add, mul_right_comm]

/-- **From a Rényi bound to an `(ε, δ)` bound** (Mironov, Proposition 3): if `α > 1`, `ρ ≥ 0`,
`D_α(P ‖ Q) ≤ ρ` and `δ > 0`, then every set `A` satisfies
`P(A) ≤ exp (ρ + log (1/δ) / (α - 1)) Q(A) + δ`. -/
theorem measureReal_le_of_renyiDiv_le (hα : 1 < α) {ρ : ℝ≥0} (hρ : renyiDiv α P Q ≤ ρ) {δ : ℝ}
    (hδ : 0 < δ) (A : Set X) :
    P.real A ≤ exp (ρ + log (1 / δ) / (α - 1)) * Q.real A + δ :=
  (measureReal_le_max_of_renyiDiv_le hα hρ hδ A).trans
    (max_le_add_of_nonneg (by positivity) hδ.le)

end TauCeti
