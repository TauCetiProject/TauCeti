/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Convex.Function
import TauCeti.Analysis.Variational.FirstVariation

/-!
# Fermat's rule for gradients

At a local extremum of a real function on a real Hilbert space, a gradient vanishes. This is
Mathlib's Fréchet-derivative form of Fermat's rule (`IsLocalMax.hasFDerivAt_eq_zero`,
`IsLocalMin.hasFDerivAt_eq_zero`) read through the Riesz isometry `InnerProductSpace.toDual`.
For a convex function the converse holds: the stationary points are the global minimizers.

## Main statements

* `IsLocalMax.hasGradientAt_eq_zero`, `IsLocalMin.hasGradientAt_eq_zero`.
* `ConvexOn.gradient_eq_zero_iff_isMinOn`: for a convex function, the gradient vanishes at a point
  of differentiability exactly when the point is a global minimizer.
-/

public section

open scoped Gradient

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {f : F → ℝ} {a g : F}

/-- **Fermat's rule** for gradients: a gradient of a real function at a local minimum is
zero. -/
theorem IsLocalMin.hasGradientAt_eq_zero (h : IsLocalMin f a) (hf : HasGradientAt f g a) :
    g = 0 := by
  simpa using h.hasFDerivAt_eq_zero hf.hasFDerivAt

/-- **Fermat's rule** for gradients: a gradient of a real function at a local maximum is
zero. -/
theorem IsLocalMax.hasGradientAt_eq_zero (h : IsLocalMax f a) (hf : HasGradientAt f g a) :
    g = 0 := by
  simpa using h.hasFDerivAt_eq_zero hf.hasFDerivAt

/-- **Stationary points of a convex function are its minimizers.** If `f` is convex and
differentiable at `a`, then `∇ f a = 0` exactly when `a` is a global minimizer of `f`. -/
theorem ConvexOn.gradient_eq_zero_iff_isMinOn (hc : ConvexOn ℝ Set.univ f)
    (hf : DifferentiableAt ℝ f a) : ∇ f a = 0 ↔ IsMinOn f Set.univ a := by
  refine ⟨fun h ↦ ?_, fun h ↦
    (h.isLocalMin Filter.univ_mem).hasGradientAt_eq_zero hf.hasGradientAt⟩
  refine hc.isMinOn_of_hasFDerivWithinAt_of_forall_apply_sub_nonneg (Set.mem_univ a)
    hf.hasGradientAt.hasFDerivAt.hasFDerivWithinAt fun v _ ↦ ?_
  simp [h]
