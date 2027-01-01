/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import TauCeti.Analysis.Calculus.Gradient

/-!
# Integrability of the gradient and of the derivative

The gradient of a scalar function has the same norm as its Fréchet derivative, so the two lie in
`Lᵖ(μ)` at the same time, for every exponent `p` and every measure `μ`
(`TauCeti.memLp_gradient_iff`). This passes between estimates stated for `∇ f` and for `fderiv 𝕜 f`.
-/

public section

open InnerProductSpace MeasureTheory
open scoped Gradient

namespace TauCeti

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [MeasurableSpace F]

/-- The gradient of a function lies in `Lᵖ(μ)` exactly when its Fréchet derivative does. -/
theorem memLp_gradient_iff {p : ENNReal} {μ : Measure F} {f : F → 𝕜} :
    MemLp (∇ f) p μ ↔ MemLp (fderiv 𝕜 f) p μ := by
  rw [gradient_eq_toDual_symm_comp_fderiv]
  exact (toDual 𝕜 F).symm.lipschitzWith.memLp_comp_iff_of_antilipschitz
    (toDual 𝕜 F).symm.antilipschitzWith (map_zero _)

end TauCeti
