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
For a convex function the converse holds: the stationary points are the minimizers, and for a
concave function they are the maximizers.

## Main statements

* `IsLocalMax.hasGradientAt_eq_zero`, `IsLocalMin.hasGradientAt_eq_zero`, and
  `IsLocalMax.gradient_eq_zero`, `IsLocalMin.gradient_eq_zero` for `∇ f a`, which need no
  differentiability (the junk value of `gradient` is `0`).
* `ConvexOn.gradient_eq_zero_iff_isMinOn`, `ConcaveOn.gradient_eq_zero_iff_isMaxOn`: for a function
  convex (concave) on a neighbourhood of a point of differentiability, the gradient vanishes there
  exactly when the point is a minimizer (maximizer) on that neighbourhood.
-/

public section

open Filter
open scoped Gradient Topology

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

/-- **Fermat's rule** for `gradient`: the gradient of a real function at a local minimum is zero.
No differentiability is needed, since the gradient is `0` where `f` is not differentiable. -/
theorem IsLocalMin.gradient_eq_zero (h : IsLocalMin f a) : ∇ f a = 0 := by
  simp [gradient, h.fderiv_eq_zero]

/-- **Fermat's rule** for `gradient`: the gradient of a real function at a local maximum is zero.
No differentiability is needed, since the gradient is `0` where `f` is not differentiable. -/
theorem IsLocalMax.gradient_eq_zero (h : IsLocalMax f a) : ∇ f a = 0 := by
  simp [gradient, h.fderiv_eq_zero]

/-- **Stationary points of a convex function are its minimizers.** If `f` is convex on a
neighbourhood `s` of `a` and differentiable at `a`, then `∇ f a = 0` exactly when `a` minimizes
`f` on `s`. -/
theorem ConvexOn.gradient_eq_zero_iff_isMinOn {s : Set F} (hc : ConvexOn ℝ s f) (hs : s ∈ 𝓝 a)
    (hf : DifferentiableAt ℝ f a) : ∇ f a = 0 ↔ IsMinOn f s a := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.isLocalMin hs).hasGradientAt_eq_zero hf.hasGradientAt⟩
  refine hc.isMinOn_of_hasFDerivWithinAt_of_forall_apply_sub_nonneg (mem_of_mem_nhds hs)
    hf.hasGradientAt.hasFDerivAt.hasFDerivWithinAt fun v _ ↦ ?_
  simp [h]

/-- **Stationary points of a concave function are its maximizers.** If `f` is concave on a
neighbourhood `s` of `a` and differentiable at `a`, then `∇ f a = 0` exactly when `a` maximizes
`f` on `s`. -/
theorem ConcaveOn.gradient_eq_zero_iff_isMaxOn {s : Set F} (hc : ConcaveOn ℝ s f) (hs : s ∈ 𝓝 a)
    (hf : DifferentiableAt ℝ f a) : ∇ f a = 0 ↔ IsMaxOn f s a := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.isLocalMax hs).hasGradientAt_eq_zero hf.hasGradientAt⟩
  have hmin := hc.neg.isMinOn_of_hasFDerivWithinAt_of_forall_apply_sub_nonneg (mem_of_mem_nhds hs)
    hf.hasGradientAt.hasFDerivAt.neg.hasFDerivWithinAt fun v _ ↦ by simp [h]
  simpa using hmin.neg
