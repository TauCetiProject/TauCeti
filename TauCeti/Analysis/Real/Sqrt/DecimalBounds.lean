/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# Decimal bounds for the square roots of two and five

The intervals for `√2` and `√5` have widths `10⁻⁶` and `10⁻⁷`, respectively.
They give enough precision to round the scaled errors at the convergents
`7/5` of `√2` and `8/5` of the golden ratio to four decimal places.
-/

public section

open Real

namespace TauCeti

/-- The square root of two is greater than `1.414213`. -/
theorem sqrt_two_gt_d6 : 1.414213 < √2 :=
  lt_sqrt_of_sq_lt (by norm_num)

/-- The square root of two is less than `1.414214`. -/
theorem sqrt_two_lt_d6 : √2 < 1.414214 :=
  (sqrt_lt' (by norm_num)).2 (by norm_num)

/-- The square root of five is greater than `2.2360679`. -/
theorem sqrt_five_gt_d7 : 2.2360679 < √5 :=
  lt_sqrt_of_sq_lt (by norm_num)

/-- The square root of five is less than `2.236068`. -/
theorem sqrt_five_lt_d6 : √5 < 2.236068 :=
  (sqrt_lt' (by norm_num)).2 (by norm_num)

end TauCeti
