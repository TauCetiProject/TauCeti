/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.EReal.Operations
import TauCeti.Data.EReal.Operations

/-!
# The nonnegative part of a difference of extended reals

For `x y : EReal`, the quantity `(y - x).toENNReal` is the length of the interval from `x` to `y`,
and `0` if `y ≤ x`. With the conventions of `EReal` it is `0` for `x = y`, also at the infinite
values, and it is `∞` as soon as `x < y` and one of the two is infinite. This file collects the
rules for these lengths which hold without any finiteness hypothesis: they are additive for
consecutive intervals, continuous along increasing upper end points and decreasing lower end
points, and homogeneous. They are what a measure of intervals with extended-real end points needs.

## Main results

* `EReal.toENNReal_sub_add_toENNReal_sub`: additivity for consecutive intervals.
* `EReal.toENNReal_iSup_sub`, `EReal.toENNReal_sub_iInf`: the length is the supremum of the lengths
  along any family of upper end points, or of lower end points.
* `EReal.toENNReal_coe_mul_sub_coe_mul`: homogeneity.
-/

public section

open scoped ENNReal NNReal

namespace EReal

variable {x y z : EReal}

/-- The lengths of two consecutive intervals of `EReal` add up. -/
theorem toENNReal_sub_add_toENNReal_sub (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - y).toENNReal + (y - x).toENNReal = (z - x).toENNReal := by
  induction y with
  | bot => simp [le_bot_iff.mp hxy]
  | top => simp [top_le_iff.mp hyz]
  | coe y =>
    induction x with
    | top => simp at hxy
    | bot => simp [sub_bot (ne_bot_of_le_ne_bot (coe_ne_bot y) hyz)]
    | coe x =>
      induction z with
      | bot => simp at hyz
      | top => simp
      | coe z =>
        norm_cast at hxy hyz
        simp only [← coe_sub, real_coe_toENNReal]
        rw [← ENNReal.ofReal_add (_root_.sub_nonneg.2 hyz) (_root_.sub_nonneg.2 hxy),
          sub_add_sub_cancel]

/-- The length of an interval of `EReal` is the supremum of the lengths along a family of lower
end points. No hypothesis is needed: if `x = ⊤`, both sides are `0` or `∞` according to whether
all lower end points are `⊤`. -/
theorem toENNReal_sub_iInf {ι : Sort*} (x : EReal) (u : ι → EReal) :
    (x - ⨅ i, u i).toENNReal = ⨆ i, (x - u i).toENNReal := by
  rw [sub_iInf, gc_toENNReal_coe.l_iSup]

/-- The length of an interval of `EReal` is the supremum of the lengths along a family of upper
end points. No hypothesis is needed: if `x = ⊥`, both sides are `0` or `∞` according to whether
all upper end points are `⊥`. -/
theorem toENNReal_iSup_sub {ι : Sort*} (u : ι → EReal) (x : EReal) :
    ((⨆ i, u i) - x).toENNReal = ⨆ i, (u i - x).toENNReal := by
  have h (y : EReal) : y - x = -x - -y := by rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg, add_comm]
  have h_neg : -⨆ i, u i = ⨅ i, -u i :=
    congrArg OrderDual.ofDual (negOrderIso.map_iSup u)
  simp only [h, h_neg, toENNReal_sub_iInf]

/-- The length of an interval of `EReal` is homogeneous. -/
theorem toENNReal_coe_mul_sub_coe_mul (c : ℝ≥0) (x y : EReal) :
    (((c : ℝ≥0∞) : EReal) * y - ((c : ℝ≥0∞) : EReal) * x).toENNReal = c * (y - x).toENNReal := by
  rw [← mul_sub_of_nonneg_of_ne_top (coe_ennreal_nonneg _) (by simp),
    toENNReal_mul (coe_ennreal_nonneg _), toENNReal_coe]

end EReal
