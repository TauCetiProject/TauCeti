/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# The gradient of a finite sum

The gradient of a finite sum of functions is the sum of their gradients at every point where all
of them are differentiable. The case of two functions is `TauCeti.gradient_add`.

## Main statements

* `TauCeti.gradient_sum`: `∇ (∑ i ∈ s, f i) x = ∑ i ∈ s, ∇ (f i) x`.
-/

public section

namespace TauCeti

open scoped Gradient

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F]

/-- The gradient of a finite sum is the sum of the gradients wherever all summands are
differentiable. -/
theorem gradient_sum {ι : Type*} {s : Finset ι} {f : ι → F → 𝕜} {x : F}
    (hf : ∀ i ∈ s, DifferentiableAt 𝕜 (f i) x) :
    ∇ (∑ i ∈ s, f i) x = ∑ i ∈ s, ∇ (f i) x := by
  simp only [gradient, fderiv_sum hf, map_sum]

end TauCeti
