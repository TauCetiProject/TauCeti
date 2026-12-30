/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Comparing norms by the coefficients in a Hilbert basis

By Parseval's identity, the norm of a vector of a Hilbert space is monotone in the absolute values
of its coefficients in a Hilbert basis.

## Main results

* `HilbertBasis.norm_le_norm_of_forall_norm_inner_le`: if every coefficient of `x` is at most that
  of `y` in norm, then `‖x‖ ≤ ‖y‖`.
-/

public section

/-- If every coefficient of `x` in a Hilbert basis is at most that of `y` in norm, then
`‖x‖ ≤ ‖y‖`. -/
theorem HilbertBasis.norm_le_norm_of_forall_norm_inner_le {ι 𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (b : HilbertBasis ι 𝕜 E) {x y : E}
    (h : ∀ i, ‖inner 𝕜 (b i) x‖ ≤ ‖inner 𝕜 (b i) y‖) : ‖x‖ ≤ ‖y‖ :=
  le_of_sq_le_sq (hasSum_le (fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    (b.hasSum_norm_inner_sq x) (b.hasSum_norm_inner_sq y)) (norm_nonneg y)
