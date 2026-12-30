/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.IrwinHall.PDF
public import TauCeti.Probability.Distributions.Triangular.Basic
import TauCeti.Probability.Distributions.Triangular.Affine
import TauCeti.Probability.Distributions.Uniform.Affine

/-!
# The triangular law as a sum of two uniform variables

The sum of two independent uniform variables on intervals `(a, b]` and `(c, d]` of the same length
has the symmetric triangular law on `(a + c, b + d)`, with mode at the midpoint `a + d = b + c`.

For the unit interval this says that the Irwin–Hall law of order two is the triangular law on
`(0, 2)` with mode `1`: its density `x ↦ x⁺ - 2 (x - 1)⁺ + (x - 2)⁺` is the tent function. The
general case is its image under an affine map.

## Main results

* `TauCeti.Probability.irwinHallMeasure_two` — the Irwin–Hall law of order two is triangular;
* `TauCeti.Probability.uniformMeasure_conv_uniformMeasure` — the convolution of two uniform laws on
  intervals of the same length is triangular;
* `ProbabilityTheory.IndepFun.hasLaw_add_triangularMeasure` — the same statement for independent
  random variables.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 2,
  2nd ed., Wiley (1995), Chapter 26, Section 9.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

/-- The Irwin–Hall density of order two is the triangular density on `(0, 2)` with mode `1`. -/
@[simp]
theorem irwinHallPDFReal_two (x : ℝ) : irwinHallPDFReal 2 x = triangularPDFReal 0 2 1 x := by
  have h : irwinHallPDFReal 2 x = max x 0 - 2 * max (x - 1) 0 + max (x - 2) 0 := by
    rw [irwinHallPDFReal_eq le_rfl]
    norm_num [Finset.sum_range_succ]
    ring
  rw [h, triangularPDFReal_def]
  grind

/-- The Irwin–Hall law of order two, the law of the sum of two independent uniform variables on the
unit interval, is the triangular law on `(0, 2)` with mode `1`. -/
@[simp]
theorem irwinHallMeasure_two : irwinHallMeasure 2 = triangularMeasure 0 2 1 := by
  rw [irwinHallMeasure_eq_withDensity two_pos, triangularMeasure_eq_withDensity]
  congr 1
  ext x
  rw [irwinHallPDF_eq_ofReal, triangularPDF_eq_ofReal, irwinHallPDFReal_two]

/-- **The sum of two independent uniform variables is triangular.** The convolution of the uniform
laws on two intervals `(a, b]` and `(c, d]` of the same length is the triangular law on
`(a + c, b + d)` with mode at the midpoint `a + d`. When `b ≤ a` both sides are zero. -/
theorem uniformMeasure_conv_uniformMeasure {a b c d : ℝ} (h : b - a = d - c) :
    uniformMeasure a b ∗ uniformMeasure c d = triangularMeasure (a + c) (b + d) (a + d) := by
  rcases le_or_gt b a with hba | hab
  · rw [uniformMeasure_eq_zero_of_le hba, Measure.zero_conv,
      triangularMeasure_eq_zero_of_not fun h' ↦ by linarith [h'.1]]
  -- Both laws are affine images of the unit uniform law, with the same slope `b - a`.
  have hs : 0 < b - a := sub_pos.2 hab
  have hX := uniformMeasure_map_affine_pos 0 1 a hs
  have hY := uniformMeasure_map_affine_pos 0 1 c hs
  have hT := triangularMeasure_map_affine_pos 0 2 1 (a + c) hs
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at hX hY hT
  rw [show c + (b - a) = d by linarith] at hY
  rw [show a + c + (b - a) * 2 = b + d by linarith, show a + c + (b - a) = a + d by linarith,
    ← irwinHallMeasure_two, ← one_add_one_eq_two, irwinHallMeasure_succ, irwinHallMeasure_one,
    Measure.conv, Measure.map_map (by fun_prop) (by fun_prop)] at hT
  rw [← hX, ← hY, ← hT, Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd]
  ring

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti.Probability

/-- The sum of two independent variables, uniform on intervals `(a, b]` and `(c, d]` of the same
length, has the triangular law on `(a + c, b + d)` with mode `a + d`. -/
theorem IndepFun.hasLaw_add_triangularMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {a b c d : ℝ} (hXY : IndepFun X Y P) (hX : HasLaw X (uniformMeasure a b) P)
    (hY : HasLaw Y (uniformMeasure c d) P) (h : b - a = d - c) :
    HasLaw (X + Y) (triangularMeasure (a + c) (b + d) (a + d)) P := by
  rw [← uniformMeasure_conv_uniformMeasure h]
  exact hXY.hasLaw_add hX hY

end ProbabilityTheory
