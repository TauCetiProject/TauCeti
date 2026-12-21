/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Periodicity
import TauCeti.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Limits of the theta constants at the cusp `i∞`

As `im τ → ∞`, uniformly in `re τ`, the theta constants `θ₃(0|τ)` and `θ₄(0|τ)` tend to `1`. The
limit of `θ₃(0|τ)` is that of Mathlib's `jacobiTheta τ`, and the limit of `θ₄(0|τ)` follows from
`θ₄(0|τ) = θ₃(0|τ + 1)`.

## Main results

* `TauCeti.tendsto_jacobiThetaThree_zero_comap_im_atTop`: `θ₃(0|τ) → 1` as `im τ → ∞`.
* `TauCeti.tendsto_jacobiThetaFour_zero_comap_im_atTop`: `θ₄(0|τ) → 1` as `im τ → ∞`.
-/

public section

open Complex Filter Topology

namespace TauCeti

/-- `θ₃(0|τ) → 1` as `im τ → ∞`. -/
theorem tendsto_jacobiThetaThree_zero_comap_im_atTop :
    Tendsto (fun τ ↦ jacobiThetaThree 0 τ) (comap im atTop) (𝓝 1) :=
  tendsto_jacobiTheta_comap_im_atTop.congr fun τ ↦ (jacobiThetaThree_zero τ).symm

/-- `θ₄(0|τ) → 1` as `im τ → ∞`. -/
theorem tendsto_jacobiThetaFour_zero_comap_im_atTop :
    Tendsto (fun τ ↦ jacobiThetaFour 0 τ) (comap im atTop) (𝓝 1) := by
  have h : Tendsto (· + 1 : ℂ → ℂ) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_comap)
  simpa [Function.comp_def, jacobiThetaThree_add_one] using
    tendsto_jacobiThetaThree_zero_comap_im_atTop.comp h

end TauCeti
