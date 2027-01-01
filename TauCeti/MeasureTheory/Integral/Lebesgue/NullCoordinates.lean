/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# Lower integrals in null coordinates on the plane

The linear change of variables `(t, x) ↦ (x + t, x - t)` of the plane `ℝ × ℝ` has Jacobian
determinant `-2`, so for every function `H` on the plane

`∫∫ H(x + t, x - t) dx dt = (1 / 2) ∫ H`,

for lower Lebesgue integrals of a.e.-measurable `ℝ≥0∞`-valued functions, the left-hand side being
the iterated integral. This is how quadratic expressions in a left-moving and a right-moving wave
`F(x + t)`, `G(x - t)` are integrated over space-time, for instance in the null-form estimates for
the one-dimensional wave equation.

## Main declarations

* `TauCeti.lintegral_lintegral_comp_add_comp_sub`:
  `∫⁻ t, ∫⁻ x, H (x + t, x - t) = 2⁻¹ * ∫⁻ p, H p`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- The case of a measurable function of `lintegral_lintegral_comp_add_comp_sub`. -/
private theorem lintegral_lintegral_comp_add_comp_sub_of_measurable {H : ℝ × ℝ → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ t, ∫⁻ x, H (x + t, x - t) = 2⁻¹ * ∫⁻ p, H p := by
  -- Substitute `x = u - t` in the inner integral, swap the order of integration, and substitute
  -- `t = (u - v) / 2` in the new inner integral.
  have hshift (t : ℝ) : ∫⁻ x, H (x + t, x - t) = ∫⁻ u, H (u, u - 2 * t) := by
    rw [← lintegral_add_right_eq_self (fun u ↦ H (u, u - 2 * t)) t]
    simp only [show ∀ x : ℝ, x + t - 2 * t = x - t from fun x ↦ by ring]
  have hscale (u : ℝ) : ∫⁻ t, H (u, u - 2 * t) = 2⁻¹ * ∫⁻ v, H (u, v) := by
    have h := Measure.lintegral_comp_mul_add volume (fun v ↦ H (u, v)) (a := -2) (by norm_num) u
    simp only [neg_mul, ← sub_eq_neg_add] at h
    rw [h, abs_inv, abs_neg, abs_two, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  simp_rw [hshift]
  rw [lintegral_lintegral_swap (by fun_prop), Measure.volume_eq_prod,
    lintegral_prod _ (by fun_prop), ← lintegral_const_mul _ hH.lintegral_prod_right']
  exact lintegral_congr fun u ↦ hscale u

/-- **Integration in null coordinates.** For an a.e.-measurable `H : ℝ × ℝ → ℝ≥0∞`, the change of
variables `(t, x) ↦ (x + t, x - t)`, of Jacobian `2`, gives
`∫∫ H(x + t, x - t) dx dt = (1 / 2) ∫ H`, with the iterated integral on the left. -/
theorem lintegral_lintegral_comp_add_comp_sub {H : ℝ × ℝ → ℝ≥0∞} (hH : AEMeasurable H) :
    ∫⁻ t, ∫⁻ x, H (x + t, x - t) = 2⁻¹ * ∫⁻ p, H p := by
  -- `H` agrees with the measurable `hH.mk H` off a measurable null set `N`, and the measurable
  -- case applied to the indicator of `N` shows that almost every horizontal section of the
  -- preimage of `N` under `(t, x) ↦ (x + t, x - t)` is null.
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hH.ae_eq_mk)
  have hNm : Measurable (N.indicator fun _ ↦ (1 : ℝ≥0∞)) := measurable_const.indicator hN
  have hind := lintegral_lintegral_comp_add_comp_sub_of_measurable hNm
  have hNm' : Measurable (Function.uncurry fun t x : ℝ ↦
      N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + t, x - t)) :=
    hNm.comp (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.2 + p.1, p.2 - p.1))
  rw [lintegral_indicator_const hN, hN0, mul_zero, mul_zero,
    lintegral_eq_zero_iff hNm'.lintegral_prod_right] at hind
  have hae : ∀ᵐ t, ∀ᵐ x, H (x + t, x - t) = hH.mk H (x + t, x - t) := by
    filter_upwards [hind] with t ht
    rw [Pi.zero_apply, lintegral_eq_zero_iff (by fun_prop)] at ht
    filter_upwards [ht] with x hx
    by_contra hne
    simp [hsub hne] at hx
  rw [lintegral_congr_ae (hae.mono fun t ht ↦ lintegral_congr_ae ht),
    lintegral_congr_ae hH.ae_eq_mk]
  exact lintegral_lintegral_comp_add_comp_sub_of_measurable hH.measurable_mk

end TauCeti
