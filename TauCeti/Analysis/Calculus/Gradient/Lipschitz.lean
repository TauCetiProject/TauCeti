/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Gradient

/-!
# The gradient of a Lipschitz function

A `C`-Lipschitz function on a Hilbert space has a gradient of norm at most `C` at every point. No
differentiability is assumed, because the gradient is `0` where the function is not differentiable.

## Main results

* `LipschitzWith.norm_gradient_le`: `‖∇ f x‖ ≤ C` for a `C`-Lipschitz function `f`.
-/

public section

namespace TauCeti

open scoped Gradient

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F] {f : F → 𝕜}

/-- The gradient of a `C`-Lipschitz function has norm at most `C` at every point. No
differentiability is assumed: where the function is not differentiable, its gradient is `0`. -/
theorem _root_.LipschitzWith.norm_gradient_le {C : NNReal} (hf : LipschitzWith C f) (x : F) :
    ‖∇ f x‖ ≤ C :=
  (norm_gradient_eq_norm_fderiv f x).trans_le (norm_fderiv_le_of_lipschitz 𝕜 hf)

end TauCeti
