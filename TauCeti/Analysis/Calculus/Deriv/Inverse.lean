/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Order.Monotone.InvFunOn
import TauCeti.Topology.Order.IntermediateValue

/-!
# Derivative of the inverse of a strictly monotone real function

Let `f : ℝ → ℝ` be continuous and strictly monotone on a neighbourhood `s` of `x`, with nonzero
derivative `f'` at `x`. Then `f '' s` is a neighbourhood of `f x`
(`StrictMonoOn.image_mem_nhds`), so the inverse
`invFunOn f s` is continuous at `f x` and has derivative `f'⁻¹` there
(`StrictMonoOn.hasDerivAt_invFunOn`).

A differentiable function `f : ℝ → ℝ` with a differentiable left inverse has a derivative that
never vanishes, by the chain rule. If moreover the derivative is continuous, it keeps one sign by
the intermediate value theorem, so it is positive everywhere as soon as it is positive at one
point (`Function.LeftInverse.deriv_pos`).
-/

public section

open Filter Function Set Topology

/-- The inverse `invFunOn f s` of a function `f : ℝ → ℝ` that is continuous and strictly monotone
on a neighbourhood `s` of `x`, with nonzero derivative `f'` at `x`, has derivative `f'⁻¹` at
`f x`. -/
theorem StrictMonoOn.hasDerivAt_invFunOn {f : ℝ → ℝ} {s : Set ℝ} {f' x : ℝ}
    (hf : StrictMonoOn f s) (hcont : ContinuousOn f s) (hs : s ∈ 𝓝 x) (hderiv : HasDerivAt f f' x)
    (hf' : f' ≠ 0) : HasDerivAt (Function.invFunOn f s) f'⁻¹ (f x) := by
  have hx : x ∈ s := mem_of_mem_nhds hs
  have hinv : LeftInvOn (Function.invFunOn f s) f s := hf.injOn.leftInvOn_invFunOn
  have hnhds : f '' s ∈ 𝓝 (f x) := hf.image_mem_nhds hcont hs
  refine HasDerivAt.of_local_left_inverse ?_ (by rwa [hinv hx]) hf' ?_
  · refine hf.invFunOn.continuousAt_of_image_mem_nhds hnhds ?_
    rwa [hinv.image_image, hinv hx]
  · filter_upwards [hnhds]
    rintro _ ⟨y, hy, rfl⟩
    rw [hinv hy]

/-- A real function `f` with continuous derivative and a differentiable left inverse `g` has
positive derivative everywhere as soon as its derivative is positive at one point: the chain rule
for `g ∘ f = id` shows that the derivative of `f` never vanishes, and by the intermediate value
theorem it keeps its sign. -/
theorem Function.LeftInverse.deriv_pos {f g : ℝ → ℝ} (hgf : LeftInverse g f)
    (hf : Differentiable ℝ f) (hf' : Continuous (deriv f)) (hg : Differentiable ℝ g) {x₀ : ℝ}
    (h₀ : 0 < deriv f x₀) (x : ℝ) : 0 < deriv f x := by
  have hne (u : ℝ) : deriv f u ≠ 0 := by
    have hcomp := (hg (f u)).hasDerivAt.comp u (hf u).hasDerivAt
    have hid : HasDerivAt (g ∘ f) 1 u := by
      rw [hgf.comp_eq_id]
      exact hasDerivAt_id u
    intro h0
    rw [h0, mul_zero] at hcomp
    exact zero_ne_one (hcomp.unique hid)
  by_contra hx
  obtain ⟨u, hu⟩ := intermediate_value_univ x x₀ hf' ⟨not_lt.mp hx, h₀.le⟩
  exact hne u hu
