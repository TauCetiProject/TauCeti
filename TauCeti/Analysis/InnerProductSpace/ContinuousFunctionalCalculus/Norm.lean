/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Norm bounds for the continuous functional calculus over `RCLike`

On a Hilbert space `E` over `RCLike 𝕜`, the continuous functional calculus of bounded self-adjoint
operators, `cfc f T` for `f : ℝ → ℝ`, is available for every real algebra structure on
`E →L[𝕜] E` compatible with the `𝕜`-action. Mathlib's norm bound `norm_cfc_le` needs an isometric
calculus and a normed `ℝ`-algebra structure on the operators, which such an abstract real algebra
structure does not provide. This file proves the bound `‖f(T)‖ ≤ c` whenever `|f| ≤ c` on the
spectrum of `T` directly, by realification: `T ↦ T.restrictScalars ℝ` preserves norms and spectra
and intertwines the two calculi, and the calculus on a real Hilbert space is isometric.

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
if `|f t| ≤ c` at every point `t` of the spectrum of `T`, then `‖cfc f T‖ ≤ c`. This is the
counterpart of Mathlib's `norm_cfc_le`, which does not apply to an abstract real algebra structure
on the operators. -/
theorem norm_cfc_le_of_abs_le {f : ℝ → ℝ} {T : E →L[𝕜] E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t ∈ spectrum ℝ T, |f t| ≤ c) : ‖cfc f T‖ ≤ c := by
  -- Synthesized before the real inner product is introduced; see `restrictScalars_cfc`.
  have : IsScalarTower ℝ ℝ (E →L[𝕜] E) := inferInstance
  let := InnerProductSpace.rclikeToReal 𝕜 E
  rw [← norm_restrictScalars (𝕜' := ℝ), restrictScalars_cfc]
  exact _root_.norm_cfc_le hc fun t ht ↦ by
    simpa using h t (by rwa [spectrum_restrictScalars] at ht)

end ContinuousLinearMap
