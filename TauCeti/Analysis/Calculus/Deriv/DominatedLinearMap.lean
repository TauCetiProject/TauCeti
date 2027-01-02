/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Derivatives of dominated linear images

If two linear maps satisfy `‖Φ u‖ ≤ C ‖Ψ u‖`, then differentiability of `z ↦ Ψ (f z)` implies
that of `z ↦ Φ (f z)`, with the corresponding derivative (`HasDerivAt.linearMap_of_norm_le`). This
transfers strong differentiability of a family of operators from one norm to a weaker one, for
instance from a Sobolev norm to the value of a derivative at a point.
-/

public section

variable {𝕜 F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Differentiability passes to dominated linear images.** If `‖Φ u‖ ≤ C ‖Ψ u‖` for linear maps
`Φ` and `Ψ`, and `z ↦ Ψ (f z)` has the derivative `Ψ f'` at `r`, then `z ↦ Φ (f z)` has the
derivative `Φ f'` at `r`. -/
theorem HasDerivAt.linearMap_of_norm_le {X G : Type*} [AddCommGroup X] [Module 𝕜 X]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] {Φ : X →ₗ[𝕜] F} {Ψ : X →ₗ[𝕜] G} {C : ℝ}
    (hΦ : ∀ u, ‖Φ u‖ ≤ C * ‖Ψ u‖) {f : 𝕜 → X} {f' : X} {r : 𝕜}
    (h : HasDerivAt (fun z ↦ Ψ (f z)) (Ψ f') r) :
    HasDerivAt (fun z ↦ Φ (f z)) (Φ f') r := by
  rw [hasDerivAt_iff_isLittleO] at h ⊢
  refine Asymptotics.IsBigO.trans_isLittleO (.of_bound C (.of_forall fun z ↦ ?_)) h
  simpa only [map_sub, map_smul] using hΦ (f z - f r - (z - r) • f')
