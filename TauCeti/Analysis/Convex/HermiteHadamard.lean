/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.ConditionalProbability
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Order.Interval.Set.Disjoint

/-!
# The Hermite–Hadamard inequality

For `a < b` and a function `φ` convex on `[a, b]`, the mean value of `φ` over `[a, b]` lies
between its value at the midpoint and the mean of its values at the endpoints:

`φ ((a + b) / 2) ≤ (b - a)⁻¹ ∫_a^b φ ≤ (φ a + φ b) / 2`.

A convex function on `[a, b]` need not be continuous at the endpoints, but it is integrable on
`[a, b]` (`ConvexOn.integrableOn_Icc`), so integrability is not a hypothesis.

The left inequality is an equality exactly when `φ` agrees with an affine function on the open
interval `(a, b)`. Convexity on `[a, b]` requires the endpoint values to be at least the
corresponding affine values. Right equality requires agreement on all of `[a, b]`.

## Main results

* `TauCeti.hermite_hadamard`: the Hermite–Hadamard inequality.
* `TauCeti.hermite_hadamard_left_eq_iff`, `TauCeti.hermite_hadamard_right_eq_iff`: the equality
  cases of the two inequalities.
* `ConvexOn.sub_mul_le_intervalIntegral_midpoint`: the lower bound without normalization.
* `ConvexOn.intervalIntegral_le_sub_mul_endpoints`: the upper bound without normalization.
* `ConvexOn.sum_mul_le_intervalIntegral_midpoint`: the lower bound summed over separated
  centered intervals.

## Implementation notes

For `x ∈ [a, b]` the reflection `a + b - x` lies in `[a, b]`, and
`2 φ ((a + b) / 2) ≤ φ x + φ (a + b - x) ≤ φ a + φ b` by `ConvexOn.two_mul_map_add_div_two_le` and
`ConvexOn.map_add_map_add_sub_le`. Integrating over `[a, b]`, where the reflection
preserves the integral, gives both inequalities.

Left equality is Jensen equality for the uniform measure on `(a, b)`. Continuity extends
almost everywhere agreement with a supporting line to the whole open interval.
For right equality, the nonnegative gap between the chord and `φ` has integral zero,
so it vanishes on the interior by `ContinuousOn.eqOn_zero_of_intervalIntegral_eq_zero`.

## References

* P. S. Bullen, *Handbook of Means and Their Inequalities* (2003), Chapter I, §4.1,
  Theorem 9 (p. 29).
* C. P. Niculescu, L.-E. Persson, *Convex Functions and Their Applications*, 2nd ed., Springer
  (2018), (1.32) (p. 60).
-/

public section

open Set MeasureTheory

variable {a b : ℝ} {φ : ℝ → ℝ}

namespace TauCeti

/-- **The Hermite–Hadamard inequality**: for `a < b` and `φ` convex on `[a, b]`, the mean value
of `φ` over `[a, b]` lies between `φ ((a + b) / 2)` and `(φ a + φ b) / 2`. -/
theorem hermite_hadamard (hab : a < b) (hφ : ConvexOn ℝ (Icc a b) φ) :
    φ ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, φ x ∧
      (b - a)⁻¹ * ∫ x in a..b, φ x ≤ (φ a + φ b) / 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hi : IntervalIntegrable φ volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hφ.integrableOn_Icc
  have hi' : IntervalIntegrable (fun x ↦ φ (a + b - x)) volume a b := by
    simpa using (hi.comp_sub_left (a + b)).symm
  -- Reflecting `x ↦ a + b - x` preserves the integral, so the integral of
  -- `φ x + φ (a + b - x)` is twice that of `φ`.
  have h₂ : ∫ x in a..b, (φ x + φ (a + b - x)) = 2 * ∫ x in a..b, φ x := by
    rw [intervalIntegral.integral_add hi hi', intervalIntegral.integral_comp_sub_left,
      add_sub_cancel_right, add_sub_cancel_left]
    ring
  have hlow := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const (hi.add hi')
    fun x hx ↦ hφ.two_mul_map_add_div_two_le hx
  have hup := intervalIntegral.integral_mono_on hab.le (hi.add hi') intervalIntegrable_const
    fun x hx ↦ hφ.map_add_map_add_sub_le hx
  rw [h₂, intervalIntegral.integral_const, smul_eq_mul] at hlow hup
  constructor
  · rw [le_inv_mul_iff₀ hba]
    nlinarith
  · rw [inv_mul_le_iff₀ hba]
    nlinarith

end TauCeti

/-- The integral of a convex function on an ordered interval is at least the width times
its value at the midpoint. This is the lower Hermite–Hadamard bound without normalization. -/
theorem ConvexOn.sub_mul_le_intervalIntegral_midpoint (hφ : ConvexOn ℝ (Icc a b) φ)
    (hab : a ≤ b) : (b - a) * φ ((a + b) / 2) ≤ ∫ x in a..b, φ x := by
  rcases hab.lt_or_eq with hlt | rfl
  · exact (le_inv_mul_iff₀ (sub_pos.mpr hlt)).mp (TauCeti.hermite_hadamard hlt hφ).1
  · simp

/-- The integral of a convex function on an ordered interval is at most the width times the mean
of its values at the endpoints. This is the upper Hermite–Hadamard bound without normalization. -/
theorem ConvexOn.intervalIntegral_le_sub_mul_endpoints (hφ : ConvexOn ℝ (Icc a b) φ)
    (hab : a ≤ b) : ∫ x in a..b, φ x ≤ (b - a) * ((φ a + φ b) / 2) := by
  rcases hab.lt_or_eq with hlt | rfl
  · exact (inv_mul_le_iff₀ (sub_pos.mpr hlt)).mp (TauCeti.hermite_hadamard hlt hφ).2
  · simp

/-- The weighted sum of midpoint values of a nonnegative convex function over separated centered
intervals is bounded by the integral over the enclosing interval `[a, b]`. Each width `r j`
is at most the distance to every other center. Negative widths are allowed, provided the
function is nonnegative also at their centers, which may lie outside `[a, b]`. -/
theorem ConvexOn.sum_mul_le_intervalIntegral_midpoint {ι : Type*} {s : Finset ι}
    {z r : ι → ℝ} (hφ : ConvexOn ℝ (Icc a b) φ) (hab : a ≤ b)
    (hφ₀ : ∀ t ∈ Icc a b, 0 ≤ φ t) (hneg : ∀ j ∈ s, r j < 0 → 0 ≤ φ (z j))
    (hends : ∀ j ∈ s, a ≤ z j - r j / 2 ∧ z j + r j / 2 ≤ b)
    (hsep : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → r j ≤ |z j - z k|) :
    ∑ j ∈ s, r j * φ (z j) ≤ ∫ t in a..b, φ t := by
  let l j := z j - r j / 2
  let u j := z j + r j / 2
  have hdisj : (s : Set ι).PairwiseDisjoint (fun j ↦ Ioc (l j) (u j)) := by
    intro j hj k hk hjk
    have hjk' := hsep j hj k hk hjk
    have hkj' := hsep k hk j hj hjk.symm
    rw [abs_sub_comm] at hkj'
    exact Ioc_disjoint_Ioc_of_add_le_abs_sub (r := r j / 2) (s := r k / 2) (by linarith)
  have hint : IntegrableOn φ (Ioc a b) := hφ.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsubIoc (j) (hj : j ∈ s) : Ioc (l j) (u j) ⊆ Ioc a b :=
    Ioc_subset_Ioc (hends j hj).1 (hends j hj).2
  rw [intervalIntegral.integral_of_le hab]
  calc
    _ ≤ ∑ j ∈ s, ∫ t in Ioc (l j) (u j), φ t := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hw : u j - l j = r j := by dsimp only [u, l]; ring
      rcases le_or_gt (l j) (u j) with hlu | hlu
      · have hsub : Icc (l j) (u j) ⊆ Icc a b :=
          Icc_subset_Icc (hends j hj).1 (hends j hj).2
        have hz : (l j + u j) / 2 = z j := by dsimp only [u, l]; ring
        simpa only [hw, hz, intervalIntegral.integral_of_le hlu] using
          (hφ.subset hsub (convex_Icc _ _)).sub_mul_le_intervalIntegral_midpoint hlu
      · rw [Ioc_eq_empty (not_lt_of_gt hlu), setIntegral_empty]
        have hr : r j < 0 := hw ▸ sub_neg.mpr hlu
        exact mul_nonpos_of_nonpos_of_nonneg hr.le (hneg j hj hr)
    _ = ∫ t in ⋃ j ∈ s, Ioc (l j) (u j), φ t :=
      (integral_biUnion_finset s (fun _ _ ↦ measurableSet_Ioc) hdisj fun j hj ↦
        hint.mono_set (hsubIoc j hj)).symm
    _ ≤ _ := setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ hφ₀ t (Ioc_subset_Icc_self ht))
      (.of_forall fun _ ht ↦ iUnion₂_subset hsubIoc ht)

namespace TauCeti

open ProbabilityTheory in
/-- For an interval integrable function convex on the open interval, equality in the
lower Hermite–Hadamard bound characterizes affine agreement there. -/
theorem hermite_hadamard_left_eq_iff_of_intervalIntegrable (hab : a < b)
    (hφ : ConvexOn ℝ (Ioo a b) φ) (hi : IntervalIntegrable φ volume a b) :
    φ ((a + b) / 2) = (b - a)⁻¹ * ∫ x in a..b, φ x ↔
      ∃ c d : ℝ, ∀ x ∈ Ioo a b, φ x = c * x + d := by
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hba := sub_pos.mpr hab
  constructor
  · intro h
    -- Normalize volume on the open interval to apply Jensen equality to the identity.
    let μ := cond volume (Ioo a b)
    have hpos := (isOpen_Ioo.measure_pos volume ⟨_, hm⟩).ne'
    have hfin : volume (Ioo a b) ≠ ⊤ := by simp
    have : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite hpos hfin
    have hint {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b) : Integrable g μ :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp hg).integrable.smul_measure
        (ENNReal.inv_ne_top.mpr hpos)
    have havg (g : ℝ → ℝ) : ∫ x, g x ∂μ = (b - a)⁻¹ * ∫ x in a..b, g x := by
      unfold μ ProbabilityTheory.cond
      rw [intervalIntegral.integral_eq_integral_Ioo_of_le hab.le,
        integral_smul_measure, ENNReal.toReal_inv, Real.volume_Ioo,
        ENNReal.toReal_ofReal hba.le, smul_eq_mul]
    have hmid : ∫ x, x ∂μ = (a + b) / 2 := by
      rw [havg (fun x ↦ x), integral_id]
      field_simp
      ring
    obtain ⟨c, _, hae⟩ := (hφ.map_integral_eq_integral_comp_iff (μ := μ) (f := id)
      isOpen_Ioo (ae_cond_mem measurableSet_Ioo)
      (hint (continuous_id.intervalIntegrable _ _)) (hint hi)).mp (by
        simp only [id_eq, hmid, havg φ, h])
    simp only [id_eq, hmid] at hae
    unfold μ ProbabilityTheory.cond at hae
    rw [Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr hfin)] at hae
    refine ⟨c, φ ((a + b) / 2) - c * ((a + b) / 2), ?_⟩
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo
      (hφ.continuousOn isOpen_Ioo)
      (by fun_prop)
    filter_upwards [hae] with x hx
    rw [hx]
    ring
  · rintro ⟨c, d, h⟩
    rw [intervalIntegral.integral_congr_Ioo_of_le hab.le h, h _ hm,
      intervalIntegral.integral_mul_add, inv_mul_cancel_left₀ hba.ne']

/-- **Equality in the left Hermite–Hadamard inequality** for a function convex on
`[a, b]` requires affine agreement only on the open interval `(a, b)`. -/
theorem hermite_hadamard_left_eq_iff (hab : a < b) (hφ : ConvexOn ℝ (Icc a b) φ) :
    φ ((a + b) / 2) = (b - a)⁻¹ * ∫ x in a..b, φ x ↔
      ∃ c d : ℝ, ∀ x ∈ Ioo a b, φ x = c * x + d :=
  hermite_hadamard_left_eq_iff_of_intervalIntegrable hab
    (hφ.subset Ioo_subset_Icc_self (convex_Ioo a b))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hφ.integrableOn_Icc)

/-- **Equality in the right Hermite–Hadamard inequality**: for `a < b` and `φ` convex on
`[a, b]`, `(b - a)⁻¹ ∫_a^b φ = (φ a + φ b) / 2` exactly when `φ` agrees with an affine function
on the closed interval `[a, b]`. -/
theorem hermite_hadamard_right_eq_iff (hab : a < b) (hφ : ConvexOn ℝ (Icc a b) φ) :
    (b - a)⁻¹ * ∫ x in a..b, φ x = (φ a + φ b) / 2 ↔
      ∃ c d : ℝ, ∀ x ∈ Icc a b, φ x = c * x + d := by
  have hba : 0 < b - a := sub_pos.2 hab
  constructor
  · intro h
    -- the chord `x ↦ c * x + d` through `(a, φ a)` and `(b, φ b)` lies above `φ` on `[a, b]`
    obtain ⟨c, d, hca, hcb⟩ : ∃ c d : ℝ, c * a + d = φ a ∧ c * b + d = φ b :=
      ⟨(φ b - φ a) / (b - a), φ a - (φ b - φ a) / (b - a) * a, by ring, by field_simp; ring⟩
    have hle : ∀ x ∈ Icc a b, φ x ≤ c * x + d := by
      intro x hx
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx
      · exact hca.ge
      · exact hcb.ge
      have key := hφ.secant_mono_aux1 (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hx.1 hx.2
      refine le_of_mul_le_mul_left ?_ hba
      linear_combination key - (b - x) * hca - (x - a) * hcb
    have hi : IntervalIntegrable φ volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hφ.integrableOn_Icc
    have hψ : Continuous fun x : ℝ ↦ c * x + d := by fun_prop
    -- the gap between the chord and `φ` is nonnegative on `[a, b]` with integral zero
    have hzero := ContinuousOn.eqOn_zero_of_intervalIntegral_eq_zero
      (f := fun x ↦ c * x + d - φ x)
      (hψ.continuousOn.sub (by simpa using hφ.continuousOn_interior))
      ((hψ.intervalIntegrable a b).sub hi)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦
        sub_nonneg.2 (hle x (Ioc_subset_Icc_self hx))) (by
        replace h := congrArg ((b - a) * ·) h
        rw [mul_inv_cancel_left₀ hba.ne', ← hca, ← hcb] at h
        rw [intervalIntegral.integral_sub (hψ.intervalIntegrable a b) hi,
          intervalIntegral.integral_mul_add, h]
        ring)
    refine ⟨c, d, fun x hx ↦ ?_⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hx
    exacts [hca.symm, hcb.symm, (sub_eq_zero.1 (hzero hx)).symm]
  · rintro ⟨c, d, h⟩
    rw [intervalIntegral.integral_congr fun x hx ↦ h x (by rwa [uIcc_of_le hab.le] at hx),
      h a (left_mem_Icc.2 hab.le), h b (right_mem_Icc.2 hab.le)]
    rw [intervalIntegral.integral_mul_add, inv_mul_cancel_left₀ hba.ne']
    ring

end TauCeti
