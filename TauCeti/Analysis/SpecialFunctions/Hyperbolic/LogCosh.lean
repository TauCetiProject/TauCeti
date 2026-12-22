/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# The derivatives of `log cosh`

The function `x ↦ log (cosh x)` is a smooth version of `|x|`. Its derivative is `tanh`
(`Real.hasDerivAt_log_cosh`), so its second derivative is `1 / cosh² x`, which takes values in
`(0, 1]`.

## Main results

* `Real.deriv_log_cosh`: the derivative of `log (cosh x)` is `tanh x`.
* `Real.iteratedDeriv_two_log_cosh`: the second derivative of `log (cosh x)` is `1 / cosh² x`.
-/

public section

namespace Real

/-- The derivative of `log (cosh x)` is `tanh x`. -/
theorem deriv_log_cosh : deriv (fun x => log (cosh x)) = tanh :=
  funext fun x => (hasDerivAt_log_cosh x).deriv

/-- The second derivative of `log (cosh x)` is `1 / cosh² x`. -/
theorem iteratedDeriv_two_log_cosh :
    iteratedDeriv 2 (fun x => log (cosh x)) = fun x => 1 / cosh x ^ 2 := by
  ext x
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_log_cosh, deriv_tanh]

end Real
