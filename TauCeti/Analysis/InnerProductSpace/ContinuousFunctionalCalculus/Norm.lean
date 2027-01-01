/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

/-!
# Norm bounds for the continuous functional calculus over `RCLike`

On a Hilbert space `E` over `RCLike 𝕜`, the continuous functional calculus of bounded self-adjoint
operators, `cfc f T` for `f : ℝ → ℝ`, is available for every real algebra structure on
`E →L[𝕜] E` compatible with the `𝕜`-action. Mathlib's `norm_cfc_le` requires a
`NormedAlgebra` instance. Here the scalar tower identifies the action of a real scalar with
multiplication by its image in `𝕜`, which preserves its norm. This gives the normed algebra
locally, and the isometric calculus supplies the bound.

The bound turns scalar inequalities on the spectrum into operator inequalities; for instance it
gives convergence rates of spectral regularization methods under source conditions.

## Main statements

* `ContinuousLinearMap.norm_cfc_le_of_abs_le`: `‖cfc f T‖ ≤ c` when `|f t| ≤ c` on the spectrum
  of `T`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [Algebra ℝ (E →L[𝕜] E)] [IsScalarTower ℝ 𝕜 (E →L[𝕜] E)]

/-- **Norm bound for the continuous functional calculus** on a Hilbert space over `RCLike 𝕜`:
if `|f t| ≤ c` at every point `t` of the spectrum of `T`, then `‖cfc f T‖ ≤ c`. Unlike
`norm_cfc_le`, this only assumes that the real algebra structure is compatible with `𝕜`. -/
theorem norm_cfc_le_of_abs_le {f : ℝ → ℝ} {T : E →L[𝕜] E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t ∈ spectrum ℝ T, |f t| ≤ c) : ‖cfc f T‖ ≤ c := by
  let : NormedAlgebra ℝ (E →L[𝕜] E) :=
    { ‹Algebra ℝ (E →L[𝕜] E)› with
      norm_smul_le := fun r A ↦ by
        rw [← IsScalarTower.algebraMap_smul 𝕜 r A, norm_smul, RCLike.algebraMap_eq_ofReal,
          RCLike.norm_ofReal, Real.norm_eq_abs] }
  exact _root_.norm_cfc_le hc fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using h t ht

end ContinuousLinearMap
