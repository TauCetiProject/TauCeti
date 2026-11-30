/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.NoncentralBeta.Basic

/-!
# Positivity of the noncentral Beta denominator

The noncentral Beta law is the law of `U / (U + V)`, where `U` is noncentral chi-squared and
`V` is an independent central chi-squared variable of positive degree. The first variable is
nonnegative almost surely, while the second is positive almost surely. Consequently `U + V` is
positive almost surely, including when the first shape is zero.

This shows that the ratio construction is independent of the value assigned on the zero-denominator
set. The statements also cover a negative first shape: the totalized noncentral chi-squared measure
is then zero, so the almost-everywhere assertion is vacuous.

## Main results

* `TauCeti.Probability.ae_pos_add_prod_noncentralChiSquaredMeasure_chiSquaredMeasure` proves
  positivity under the product law.
* `TauCeti.Probability.map_eq_noncentralBetaMeasure_of_eq_div_add_on_pos` identifies any
  version of the ratio that agrees wherever the denominator is positive.
* `ProbabilityTheory.IndepFun.ae_pos_add_of_hasLaw_noncentralChiSquared_chiSquared` gives the
  random-variable form.

## References

* R Core Team, *The Beta Distribution*, noncentral Beta details.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability

/-- Under the product of a noncentral chi-squared law and a positive-degree central chi-squared
law, the sum of the two coordinates is positive almost surely. No nonnegativity hypothesis on
`a` is needed: when `a < 0`, the first factor is the zero measure. -/
theorem ae_pos_add_prod_noncentralChiSquaredMeasure_chiSquaredMeasure
    (a : ℝ) (l : ℝ≥0) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ z ∂(noncentralChiSquaredMeasure (2 * a) l).prod (chiSquaredMeasure (2 * b)),
      0 < z.1 + z.2 := by
  let _ := isProbabilityMeasure_chiSquaredMeasure (mul_pos two_pos hb).le
  apply (Measure.ae_prod_iff_ae_ae (p := fun z : ℝ × ℝ ↦ 0 < z.1 + z.2)
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))).2
  filter_upwards [ae_nonneg_noncentralChiSquaredMeasure (2 * a) l] with x hx
  filter_upwards [ae_pos_chiSquaredMeasure (mul_pos two_pos hb)] with y hy
  exact add_pos_of_nonneg_of_pos hx hy

/-- Any version of the noncentral Beta ratio that agrees with `U / (U + V)` when the
denominator is positive has the noncentral Beta law. In particular, its value when `U + V = 0`
does not affect the pushforward. -/
theorem map_eq_noncentralBetaMeasure_of_eq_div_add_on_pos
    (a : ℝ) {b : ℝ} (l : ℝ≥0) (hb : 0 < b) (f : ℝ × ℝ → ℝ)
    (h : ∀ z, 0 < z.1 + z.2 → f z = z.1 / (z.1 + z.2)) :
    ((noncentralChiSquaredMeasure (2 * a) l).prod (chiSquaredMeasure (2 * b))).map f =
      noncentralBetaMeasure a b l := by
  rw [noncentralBetaMeasure_eq_map hb]
  apply Measure.map_congr
  filter_upwards [ae_pos_add_prod_noncentralChiSquaredMeasure_chiSquaredMeasure a l hb] with z hz
  exact h z hz

end TauCeti.Probability

namespace ProbabilityTheory.IndepFun

open TauCeti.Probability
open scoped NNReal

variable {Omega : Type*} [MeasurableSpace Omega] {P : Measure Omega}
  {X Y : Omega → ℝ} {a b : ℝ} {l : ℝ≥0}

/-- Independent variables with the noncentral and central chi-squared laws used in the
noncentral Beta construction have a positive sum almost surely. -/
theorem ae_pos_add_of_hasLaw_noncentralChiSquared_chiSquared
    (hXY : IndepFun X Y P) (hX : HasLaw X (noncentralChiSquaredMeasure (2 * a) l) P)
    (hY : HasLaw Y (chiSquaredMeasure (2 * b)) P) (hb : 0 < b) :
    ∀ᵐ omega ∂P, 0 < X omega + Y omega := by
  let _ := isProbabilityMeasure_chiSquaredMeasure (mul_pos two_pos hb).le
  let _ : IsFiniteMeasure P := hY.isFiniteMeasure
  have hpair := hXY.hasLaw_prod hX hY
  rw [hpair.ae_iff (by fun_prop : Measurable fun z : ℝ × ℝ ↦ 0 < z.1 + z.2)]
  exact ae_pos_add_prod_noncentralChiSquaredMeasure_chiSquaredMeasure a l hb

end ProbabilityTheory.IndepFun
