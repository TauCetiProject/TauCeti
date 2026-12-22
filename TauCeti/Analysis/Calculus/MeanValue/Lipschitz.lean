/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lipschitz constants from real derivative bounds

A differentiable map whose derivative satisfies `‖f′ x‖ ≤ C` for a real `C` is
`C.toNNReal`-Lipschitz (`TauCeti.lipschitzWith_of_norm_fderiv_le`). This is Mathlib's
`lipschitzWith_of_nnNorm_fderiv_le` with the bound on the real norm, the form in which derivative
bounds usually arise; it saves converting the bound to an `ℝ≥0` constant at each use.

The `HasFDerivAt` form with an `ℝ≥0` constant is `TauCeti.lipschitzWith_of_norm_hasFDerivAt_le` in
`TauCeti.Analysis.Calculus.MeanValue`. This lemma is kept in a separate module depending only on
Mathlib's mean value theorem, so that its users need not import that larger file.
-/

public section

namespace TauCeti

/-- The mean value theorem with a real derivative bound: a differentiable map with `‖f′ x‖ ≤ C`
at every point is `C.toNNReal`-Lipschitz. This is Mathlib's `lipschitzWith_of_nnNorm_fderiv_le`,
stated with the real norm. -/
theorem lipschitzWith_of_norm_fderiv_le {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : E → F} (hf : Differentiable 𝕜 f) {C : ℝ}
    (hC : ∀ x, ‖fderiv 𝕜 f x‖ ≤ C) : LipschitzWith C.toNNReal f :=
  lipschitzWith_of_nnNorm_fderiv_le hf fun x ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
    exact le_max_of_le_left (hC x)

end TauCeti
