/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Completion

/-!
# The derivative of an entire function from its values on a dense set

The derivative of an entire function is continuous, so a continuous function that agrees with
it on a dense subset of the complex plane agrees with it everywhere.

## Main results

* `Differentiable.hasDerivAt_of_dense`: if an entire function `f` has derivative `g z` at every
  `z` of a dense set and `g` is continuous, then `f` has derivative `g z` at every `z`.
-/

public section

open UniformSpace

/-- If an entire function `f : ℂ → E` has derivative `g z` at every point `z` of a dense set and
`g` is continuous, then `f` has derivative `g z` at every point `z`. -/
theorem Differentiable.hasDerivAt_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : ℂ → E} (hf : Differentiable ℂ f) (hg : Continuous g) {s : Set ℂ} (hs : Dense s)
    (h : ∀ z ∈ s, HasDerivAt f (g z) z) (z : ℂ) : HasDerivAt f (g z) z := by
  -- Pass to the completion, where the derivative of an entire function is continuous.
  let e : E →L[ℂ] Completion E := Completion.toComplL
  have hd : _root_.deriv (e ∘ f) = e ∘ g := funext fun w => hs.induction
    (fun w hw => (e.hasFDerivAt.comp_hasDerivAt w (h w hw)).deriv)
    (isClosed_eq (e.differentiable.comp hf).deriv.continuous (e.continuous.comp hg)) w
  have h1 := (hf z).hasDerivAt
  have h2 : e (_root_.deriv f z) = e (g z) := by
    rw [← (e.hasFDerivAt.comp_hasDerivAt z h1).deriv]
    exact congrFun hd z
  rwa [Completion.coe_injective E h2] at h1
