/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Affine reparametrizations of a profile

For a profile `φ`, the function `τ ↦ φ ((A - τ) / D)` has derivative `φ' * (-1 / D)`, where `φ'`
is the derivative of `φ` at `(A - τ) / D` (`HasDerivAt.comp_sub_div`). If `φ` vanishes on the
negative half-line, then `φ ((A - τ) / D) = 0` for `τ > A` when `D > 0`
(`TauCeti.comp_sub_div_eq_zero_of_lt`).

For a vector-valued `f`, the function `s ↦ f (a + b * s)` has derivative `b • f'`, where `f'` is the
derivative of `f` at `a + b * s` (`HasDerivAt.comp_const_add_mul`).
-/

public section

/-- The derivative of `τ ↦ φ ((A - τ) / D)`, for `φ` with derivative `φ'` at `(A - τ) / D`. -/
theorem _root_.HasDerivAt.comp_sub_div {𝕜 : Type*} [NontriviallyNormedField 𝕜] {φ : 𝕜 → 𝕜}
    {φ' A D τ : 𝕜}
    (hφ : HasDerivAt φ φ' ((A - τ) / D)) :
    HasDerivAt (fun τ => φ ((A - τ) / D)) (φ' * (-1 / D)) τ := by
  have h1 : HasDerivAt (fun τ : 𝕜 => (A - τ) / D) (-1 / D) τ := by
    simpa using ((hasDerivAt_id τ).const_sub A).div_const D
  exact hφ.comp τ h1

/-- The derivative of `s ↦ f (a + b * s)` at `x` is `b` times the derivative of `f` at
`a + b * x`. -/
theorem HasDerivAt.comp_const_add_mul {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {f' : F} {a b x : 𝕜}
    (hf : HasDerivAt f f' (a + b * x)) : HasDerivAt (fun s ↦ f (a + b * s)) (b • f') x := by
  simpa [Function.comp_def] using hf.scomp x (((hasDerivAt_id x).const_mul b).const_add a)

namespace TauCeti

/-- A function `φ` vanishing on the negative half-line gives `τ ↦ φ ((A - τ) / D)`, which
vanishes for `τ > A` when `D > 0`. -/
theorem comp_sub_div_eq_zero_of_lt {β : Type*} [Zero β] {φ : ℝ → β}
    (hneg : ∀ τ < 0, φ τ = 0) {D : ℝ} (hD : 0 < D) {A τ : ℝ} (hτ : A < τ) : φ ((A - τ) / D) = 0 :=
  hneg _ (div_neg_of_neg_of_pos (by linarith) hD)

end TauCeti
