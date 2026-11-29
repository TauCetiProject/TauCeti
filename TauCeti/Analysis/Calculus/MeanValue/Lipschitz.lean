/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lipschitz bounds from a bounded derivative

A function with a derivative `f' x` at every point, of norm at most `C`, is `C`-Lipschitz
(`TauCeti.lipschitzWith_of_norm_hasFDerivAt_le`). This is Mathlib's
`lipschitzWith_of_nnNorm_fderiv_le` stated for a given derivative `f'` with a real norm bound, the
form in which derivatives in the value of the coefficients of a nonlinear operator are usually
supplied.

## Main results

* `TauCeti.lipschitzWith_of_norm_hasFDerivAt_le`: a derivative bounded by `C` everywhere makes the
  function `C`-Lipschitz.
-/

public section

open scoped NNReal

namespace TauCeti

/-- **The mean value inequality with a given derivative.** If `f` has derivative `f' x` at every
`x`, with `‖f' x‖ ≤ C`, then `f` is `C`-Lipschitz. -/
theorem lipschitzWith_of_norm_hasFDerivAt_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E → F} {f' : E → E →L[𝕜] F} {C : ℝ≥0}
    (hf : ∀ x, HasFDerivAt f (f' x) x) (bound : ∀ x, ‖f' x‖ ≤ C) : LipschitzWith C f :=
  lipschitzWith_of_nnNorm_fderiv_le (fun x ↦ (hf x).differentiableAt) fun x ↦ by
    rw [(hf x).fderiv]
    exact_mod_cast bound x

end TauCeti
