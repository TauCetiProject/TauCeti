/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Real powers with exponent `r - 2`

The factor `t ^ (r - 2)` appears in the derivative `r |t| ^ (r - 2) t` of `|t| ^ r` and in the
duality map of an `Lʳ` norm. Multiplied by `t ^ 2` it gives back `t ^ r`
(`Real.rpow_sub_two_mul_sq`), for every real `t` and every exponent `r ≠ 0`. The form that also
holds for `r = 0`, with both sides multiplied by `r`, is `Real.mul_rpow_sub_two_mul_sq` in
`TauCeti.Analysis.SpecialFunctions.Pow.Real`.
-/

public section

namespace Real

/-- `t ^ (r - 2) * t ^ 2 = t ^ r` for `r ≠ 0` and every real `t`, including `t = 0`. -/
theorem rpow_sub_two_mul_sq {r : ℝ} (hr : r ≠ 0) (t : ℝ) : t ^ (r - 2) * t ^ 2 = t ^ r :=
  mul_left_cancel₀ hr (mul_rpow_sub_two_mul_sq r t)

end Real
