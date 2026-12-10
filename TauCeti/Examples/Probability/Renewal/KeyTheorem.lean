/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Renewal.KeyTheorem

/-!
# Examples: the key renewal theorem contains Blackwell's theorem

The window forcing `h = 1_{[0, c)}` is nonincreasing on `[0, c]`, and its convolution with the
renewal measure `U` at a time `t ≥ c` is the renewal mass `U((t - c, t])`, that is, the increment
`m(t) - m(t - c)` of the renewal function. Feeding this forcing into the bounded-age key renewal
theorem `MeasureTheory.Measure.tendsto_renewalConv_indicator_Iio` gives
`m(t) - m(t - c) → c / μ` for every nonlattice increment law of mean `μ`, with limit zero when
`μ = ∞`: the nonlattice Blackwell theorem is the special case of the key renewal theorem for
indicator forcing.

The age cell `[0, c)` is half-open and its reflection `(t - c, t]` is half-open the other way, so
an arrival exactly at the observation time `t` is counted and one exactly at `t - c` is not, in
agreement with the count over `[0, t]`.

## References

* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  second edition (1971), Chapter XI.
* V. Tassion, *Applied Stochastic Processes*, ETH Zürich lecture notes (2025), Theorems 5.13
  and 6.7.
-/

public section

open MeasureTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace TauCeti.Examples.KeyRenewalTheorem

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]

/-- The convolution of the window forcing `1_{[0, c)}` with the renewal measure at a time
`t ≥ c` is the increment `m(t) - m(t - c)` of the renewal function, for every increment law not
concentrated at zero. -/
theorem renewalConv_indicator_Iio_one_renewalMeasure (hF : F {0} < 1) {c t : ℝ≥0}
    (hct : c ≤ t) :
    renewalConv ((Iio c).indicator 1) F.renewalMeasure t =
      (F.renewalFunction t).toReal - (F.renewalFunction (t - c)).toReal := by
  have := F.isLocallyFiniteMeasure_renewalMeasure hF
  have hcell : Iio c = Ico 0 c := by
    ext s
    simp
  rw [hcell, renewalConv_indicator_Ico zero_le hct, tsub_zero,
    F.toReal_renewalFunction_sub tsub_le_self]
  simp

/-- **The key renewal theorem contains Blackwell's theorem.** For a nonlattice increment law,
the bounded-age key renewal theorem applied to the window forcing `1_{[0, c)}` gives
`m(t) - m(t - c) → c / μ`, with limit zero when the mean `μ` is infinite. -/
example (hNL : ¬ F.IsLattice) (c : ℝ≥0) :
    Tendsto (fun t ↦ (F.renewalFunction t).toReal - (F.renewalFunction (t - c)).toReal) atTop
      (𝓝 (((∫⁻ x, (x : ℝ≥0∞) ∂F)⁻¹).toReal * c)) := by
  have hkey := F.tendsto_renewalConv_indicator_Iio hNL (h := 1) c antitoneOn_const
  simp only [Pi.one_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_one] at hkey
  refine hkey.congr' ?_
  filter_upwards [eventually_ge_atTop c] with t hct
  exact renewalConv_indicator_Iio_one_renewalMeasure F
    (Measure.measure_singleton_zero_lt_one_of_not_isLattice hNL) hct

end TauCeti.Examples.KeyRenewalTheorem
