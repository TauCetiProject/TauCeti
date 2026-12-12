/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Midpoint sums under a parabola

The integral of the parabola `R - a u²` over an interval is computed in closed form, and the
means of the parabola over unit intervals centred at points that are pairwise at least `1` apart
sum to at most the area `(4 / 3) R √(R / a)` between the parabola and the axis: the unit intervals
do not overlap, and the parabola lies below its positive part.

## Main results

* `TauCeti.integral_sub_mul_sq`: `∫_{u₀}^{u₁} (R - a u²) du = R (u₁ - u₀) - a (u₁³ - u₀³) / 3`.
* `TauCeti.sum_sub_mul_sq_add_le`: at points `x_i` that are pairwise at least `1` apart, the
  values `R - a (x_i² + 1 / 12)` (the means of the parabola `R - a u²` over the unit intervals
  centred at the `x_i`) sum to at most `(4 / 3) R √(R / a)`, the area under the parabola.
-/

public section

open MeasureTheory Set Real

namespace TauCeti

/-- `∫_{u₀}^{u₁} (R - a u²) du = R (u₁ - u₀) - a (u₁³ - u₀³) / 3`. -/
theorem integral_sub_mul_sq (R a u₀ u₁ : ℝ) :
    ∫ u in u₀..u₁, (R - a * u ^ 2) = R * (u₁ - u₀) - a * (u₁ ^ 3 - u₀ ^ 3) / 3 := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((by fun_prop : Continuous fun u : ℝ ↦ a * u ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  simp only [intervalIntegral.integral_const, integral_pow, smul_eq_mul]
  ring

/-- **Midpoint sums under a parabola.** If the points `x i` are pairwise at least `1` apart, then
`∑ i, (R - a (x i² + 1 / 12)) ≤ (4 / 3) R √(R / a)`. The summand is the mean of the parabola
`R - a u²` over the unit interval centred at `x i`, and the right side is the area between the
parabola and the axis (zero when `R ≤ 0`). -/
theorem sum_sub_mul_sq_add_le {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : (s : Set ι).Pairwise fun i j ↦ 1 ≤ |x i - x j|) {a : ℝ} (ha : 0 < a) (R : ℝ) :
    ∑ i ∈ s, (R - a * (x i ^ 2 + 1 / 12)) ≤ 4 / 3 * R * √(R / a) := by
  rcases le_or_gt R 0 with hR | hR
  · rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hR ha.le), mul_zero]
    exact Finset.sum_nonpos fun i _ ↦ by nlinarith [sq_nonneg (x i)]
  set r := √(R / a) with hr
  have har : a * r ^ 2 = R := by
    rw [hr, Real.sq_sqrt (div_nonneg hR.le ha.le)]
    field_simp
  -- `g = (R - a u²)₊` is continuous with support in `[-r, r]`
  set g : ℝ → ℝ := fun u ↦ max (R - a * u ^ 2) 0
  have hgc : Continuous g := by fun_prop
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hg0 : ∀ u, u ∉ Icc (-r) r → g u = 0 := fun u hu ↦ max_eq_right <| by
    have : r ^ 2 < u ^ 2 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hu | hu <;> nlinarith
    nlinarith
  have hgi : Integrable g :=
    hgc.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc hg0)
  -- each summand is the integral of the parabola over a unit interval, so at most that of `g`
  have hterm : ∀ i ∈ s,
      R - a * (x i ^ 2 + 1 / 12) ≤ ∫ u in Ioc (x i - 1 / 2) (x i + 1 / 2), g u := fun i _ ↦ by
    rw [← intervalIntegral.integral_of_le (by linarith)]
    refine le_of_eq_of_le (by rw [integral_sub_mul_sq]; ring) (intervalIntegral.integral_mono_on
      (by linarith) (intervalIntegrable_const.sub ((by fun_prop : Continuous fun u : ℝ ↦
        a * u ^ 2).intervalIntegrable _ _)) (hgc.intervalIntegrable _ _) fun u _ ↦ le_max_left _ _)
  have hdisj : (s : Set ι).Pairwise
      (Function.onFun Disjoint fun i ↦ Ioc (x i - 1 / 2) (x i + 1 / 2)) := by
    intro i hi j hj hij
    rw [Function.onFun, Ioc_disjoint_Ioc]
    rcases le_abs'.1 (hx hi hj hij) with h | h
    · exact (min_le_left _ _).trans (le_trans (by linarith) (le_max_right _ _))
    · exact (min_le_right _ _).trans (le_trans (by linarith) (le_max_left _ _))
  calc ∑ i ∈ s, (R - a * (x i ^ 2 + 1 / 12))
      ≤ ∑ i ∈ s, ∫ u in Ioc (x i - 1 / 2) (x i + 1 / 2), g u := Finset.sum_le_sum hterm
    _ = ∫ u in ⋃ i ∈ s, Ioc (x i - 1 / 2) (x i + 1 / 2), g u :=
        (integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioc) hdisj
          fun _ _ ↦ hgi.integrableOn).symm
    _ ≤ ∫ u, g u :=
        setIntegral_le_integral hgi (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)
    _ = ∫ u in (-r)..r, (R - a * u ^ 2) := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg0, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith)]
        refine intervalIntegral.integral_congr fun u hu ↦ max_eq_left ?_
        rw [uIcc_of_le (by linarith), mem_Icc] at hu
        nlinarith [mul_nonneg (mul_nonneg ha.le (sub_nonneg.2 hu.2)) (neg_le_iff_add_nonneg.1 hu.1)]
    _ = 4 / 3 * R * r := by
        rw [integral_sub_mul_sq, ← har]
        ring

end TauCeti
