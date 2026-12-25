/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Normed.Field.Basic

/-!
# The quotient `exp L / u` for small `L` and `u` near `1`

Mathlib's `Complex.norm_exp_sub_one_le` gives `‖exp L - 1‖ ≤ 2 ‖L‖` for `‖L‖ ≤ 1`. Comparing
`exp L` with a second number `u` near `1`, relative to `u`, gives
`‖exp L / u - 1‖ ≤ (2 ‖L‖ + ‖u - 1‖) / (1 - ‖u - 1‖)` for `‖u - 1‖ < 1`, the case `D = exp L` of
`TauCeti.norm_div_sub_one_le`. This is the form in which
a root `exp L` of a product close to `1` is compared with one of the factors.

## Main results

* `Complex.norm_exp_div_sub_one_le`: for `‖L‖ ≤ 1` and `‖u - 1‖ < 1`,
  `‖exp L / u - 1‖ ≤ (2 ‖L‖ + ‖u - 1‖) / (1 - ‖u - 1‖)`.
-/

public section

namespace Complex

/-- **`exp L / u` is near `1` when `L` is small and `u` is near `1`.** For `‖L‖ ≤ 1` and
`‖u - 1‖ < 1`, `‖exp L / u - 1‖ ≤ (2 ‖L‖ + ‖u - 1‖) / (1 - ‖u - 1‖)`. This is
`TauCeti.norm_div_sub_one_le` with `D = exp L` and `Complex.norm_exp_sub_one_le`. -/
theorem norm_exp_div_sub_one_le {L u : ℂ} (hL : ‖L‖ ≤ 1) (hu : ‖u - 1‖ < 1) :
    ‖exp L / u - 1‖ ≤ (2 * ‖L‖ + ‖u - 1‖) / (1 - ‖u - 1‖) :=
  (TauCeti.norm_div_sub_one_le hu).trans
    (div_le_div_of_nonneg_right (by linarith [norm_exp_sub_one_le hL]) (by linarith))

end Complex
