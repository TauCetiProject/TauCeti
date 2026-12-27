/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.EulerDeriv.Basic

/-!
# Shifted Euler differentiation

The canonical shifted Euler operator and its iterates depend only on the germ of their argument.
These declarations are extracted from `TauCeti.Analysis.SpecialFunctions.Eulerian`.
-/

public noncomputable section

open Filter Topology

namespace TauCeti

/-- Shifted Euler differential operator `f ↦ (w ↦ w * deriv f w + c * f w)`. -/
noncomputable def shiftedEulerOp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (c : 𝕜) (f : 𝕜 → 𝕜) (w : 𝕜) : 𝕜 :=
  w * deriv f w + c * f w

/-- Pointwise evaluation of `shiftedEulerOp`. -/
@[simp]
theorem shiftedEulerOp_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (c : 𝕜) (f : 𝕜 → 𝕜) (w : 𝕜) :
    shiftedEulerOp c f w = w * deriv f w + c * f w := by rfl

/-- Iterates of `shiftedEulerOp c` depend only on the germ of their argument: if `f` and `g` agree
near `z`, so do `(shiftedEulerOp c)^[k] f` and `(shiftedEulerOp c)^[k] g`. -/
theorem _root_.Filter.EventuallyEq.iterate_shiftedEulerOp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {f g : 𝕜 → 𝕜} {z : 𝕜}
    (h : f =ᶠ[𝓝 z] g) (c : 𝕜) (k : ℕ) :
    (shiftedEulerOp c)^[k] f =ᶠ[𝓝 z] (shiftedEulerOp c)^[k] g := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    filter_upwards [ih.eventuallyEq_nhds] with w hw
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', shiftedEulerOp_apply,
      shiftedEulerOp_apply, hw.deriv_eq, hw.eq_of_nhds]

end TauCeti
