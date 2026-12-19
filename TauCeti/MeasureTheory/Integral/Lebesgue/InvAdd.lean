/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# The reciprocal on an interval of length one

By convexity of `t ↦ t⁻¹` on `(0, ∞)`, its integral over an interval of length one is at least
its value at the midpoint:

`(d + s + 2⁻¹)⁻¹ ≤ ∫⁻ y in (s, s + 1], (d + y)⁻¹`

for all real `d` and `s`, in `ℝ≥0∞`, and by strict convexity the inequality is strict when
`-2⁻¹ < d + s`. When `d + s ≤ 0` the right side is `∞`: the integrand
`(ENNReal.ofReal (d + y))⁻¹` is at least `(y - s)⁻¹`, which is not integrable at `s`.

## Main results

* `TauCeti.setLIntegral_Ioc_inv_ofReal_eq_top`: the right side is `∞` when `d + s ≤ 0`;
* `TauCeti.inv_ofReal_lt_setLIntegral_Ioc`: the strict midpoint bound for `-2⁻¹ < d + s`;
* `TauCeti.inv_ofReal_le_setLIntegral_Ioc`: the midpoint bound above, for all `d` and `s`.

## Implementation notes

For `0 ≤ d + s` and `c = d + s + 2⁻¹`, the function
`t ↦ (2 c - t) / c² + (c - t)² / (c² (c + 2⁻¹))`, the tangent line of `t ↦ t⁻¹` at `c` plus a
quadratic correction, lies below `t ↦ t⁻¹` on `(0, c + 2⁻¹]`, and its integral over `(s, s + 1]` in
the variable `t = d + y` is `c⁻¹ + (12 c² (c + 2⁻¹))⁻¹ > c⁻¹`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- The reciprocal `(d + y)⁻¹` in `ℝ≥0∞` has integral `∞` over `(s, s + 1]` when `d + s ≤ 0`:
it is at least `(y - s)⁻¹`, which is not integrable at `s`. For `0 < d + s` the integral is
finite. -/
theorem setLIntegral_Ioc_inv_ofReal_eq_top {d s : ℝ} (h : d + s ≤ 0) :
    ∫⁻ y in Ioc s (s + 1), (ENNReal.ofReal (d + y))⁻¹ = ⊤ := by
  have hni : ¬ IntervalIntegrable (fun y ↦ (y - s)⁻¹) volume s (s + 1) := by
    rw [intervalIntegrable_sub_inv_iff, not_or, not_not]
    exact ⟨by linarith, left_mem_uIcc⟩
  have htop : ∫⁻ y in Ioc s (s + 1), ENNReal.ofReal (y - s)⁻¹ = ⊤ := by
    by_contra hne
    refine hni ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 ?_)
    exact (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
      ((ae_restrict_mem measurableSet_Ioc).mono fun y hy ↦ inv_nonneg.2 (by linarith [hy.1]))).1
      hne
  refine top_unique (htop.symm.le.trans (setLIntegral_mono' measurableSet_Ioc fun y hy ↦ ?_))
  rw [ENNReal.ofReal_inv_of_pos (by linarith [hy.1])]
  exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal (by linarith))

/-- **The strict midpoint bound for the reciprocal**: for real `d` and `s` with
`-2⁻¹ < d + s`, `(d + s + 2⁻¹)⁻¹ < ∫⁻ y in (s, s + 1], (d + y)⁻¹` in `ℝ≥0∞`. For `0 ≤ d + s`
the integral exceeds the left side by at least `(12 c² (c + 2⁻¹))⁻¹` with `c = d + s + 2⁻¹`; for
`d + s < 0` the right side is `∞`. -/
theorem inv_ofReal_lt_setLIntegral_Ioc {d s : ℝ} (h : -2⁻¹ < d + s) :
    (ENNReal.ofReal (d + s + 2⁻¹))⁻¹ < ∫⁻ y in Ioc s (s + 1), (ENNReal.ofReal (d + y))⁻¹ := by
  rcases lt_or_ge (d + s) 0 with h' | h'
  · rw [setLIntegral_Ioc_inv_ofReal_eq_top h'.le]
    exact ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (by linarith))
  obtain ⟨c, hc⟩ : ∃ c, c = d + s + 2⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by linarith
  set e : ℝ := (12 * c ^ 2 * (c + 2⁻¹))⁻¹ with he
  have hint : ∫ y in Ioc s (s + 1),
      (2 * c - (d + y)) / c ^ 2 + (c - (d + y)) ^ 2 / (c ^ 2 * (c + 2⁻¹)) = c⁻¹ + e := by
    have hg : ∀ y : ℝ, (2 * c - (d + y)) / c ^ 2 + (c - (d + y)) ^ 2 / (c ^ 2 * (c + 2⁻¹)) =
        (fun v ↦ c⁻¹ + v / c ^ 2 + v ^ 2 / (c ^ 2 * (c + 2⁻¹))) (c - d - y) := fun y ↦ by
      field_simp
      ring
    rw [← intervalIntegral.integral_of_le (by linarith)]
    simp only [hg]
    rw [intervalIntegral.integral_comp_sub_left
      (fun v ↦ c⁻¹ + v / c ^ 2 + v ^ 2 / (c ^ 2 * (c + 2⁻¹))) (c - d),
      show c - d - (s + 1) = -2⁻¹ by linarith, show c - d - s = 2⁻¹ by linarith,
      intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_div, intervalIntegral.integral_div, integral_id, integral_pow,
      intervalIntegral.integral_const, smul_eq_mul, he]
    field_simp
    ring
  have hnonneg : ∀ y ∈ Ioc s (s + 1),
      0 ≤ (2 * c - (d + y)) / c ^ 2 + (c - (d + y)) ^ 2 / (c ^ 2 * (c + 2⁻¹)) := fun y hy ↦
    add_nonneg (div_nonneg (by linarith [hy.2]) (sq_nonneg c)) (by positivity)
  rw [← hc, ← ENNReal.ofReal_inv_of_pos hc0]
  calc ENNReal.ofReal c⁻¹ < ENNReal.ofReal (c⁻¹ + e) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right _ (by positivity))
    _ = ∫⁻ y in Ioc s (s + 1),
          ENNReal.ofReal ((2 * c - (d + y)) / c ^ 2 + (c - (d + y)) ^ 2 / (c ^ 2 * (c + 2⁻¹))) := by
        rw [← hint, ofReal_integral_eq_lintegral_ofReal (by fun_prop : Continuous fun y : ℝ ↦
          (2 * c - (d + y)) / c ^ 2 + (c - (d + y)) ^ 2 / (c ^ 2 * (c + 2⁻¹))).integrableOn_Ioc
          ((ae_restrict_mem measurableSet_Ioc).mono hnonneg)]
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioc fun y hy ↦ by
        have hu : 0 < d + y := by linarith [hy.1]
        have htc : d + y ≤ c + 2⁻¹ := by linarith [hy.2]
        generalize d + y = t at hu htc ⊢
        -- `t⁻¹` exceeds its tangent line at `c` by `(c - t)² / (c² t)`, and `t ≤ c + 2⁻¹`
        have hsub : t⁻¹ - (2 * c - t) / c ^ 2 = (c - t) ^ 2 / (c ^ 2 * t) := by
          field_simp
          ring
        have hle : (c - t) ^ 2 / (c ^ 2 * (c + 2⁻¹)) ≤ (c - t) ^ 2 / (c ^ 2 * t) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
        rw [← ENNReal.ofReal_inv_of_pos hu]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The midpoint bound for the reciprocal**: for all real `d` and `s`,
`(d + s + 2⁻¹)⁻¹ ≤ ∫⁻ y in (s, s + 1], (d + y)⁻¹` in `ℝ≥0∞`. For `-2⁻¹ < d + s` this is the
strict bound `TauCeti.inv_ofReal_lt_setLIntegral_Ioc`; otherwise the right side is `∞`. -/
theorem inv_ofReal_le_setLIntegral_Ioc (d s : ℝ) :
    (ENNReal.ofReal (d + s + 2⁻¹))⁻¹ ≤ ∫⁻ y in Ioc s (s + 1), (ENNReal.ofReal (d + y))⁻¹ := by
  rcases lt_or_ge (-2⁻¹) (d + s) with h | h
  · exact (inv_ofReal_lt_setLIntegral_Ioc h).le
  · rw [setLIntegral_Ioc_inv_ofReal_eq_top (by linarith)]
    exact le_top

end TauCeti
