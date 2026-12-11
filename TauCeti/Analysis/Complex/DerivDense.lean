/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Completion

/-!
# The derivative of a holomorphic function from its values on a dense set

The derivative of a function holomorphic on an open set is continuous there, so a continuous
function on that set that agrees with it on a set `s` agrees with it at every point of the open
set in the closure of `s`.

## Main results

* `DifferentiableOn.hasDerivAt_of_mem_closure`: if `f` is holomorphic on an open set `U`, has
  derivative `g w` at every `w ∈ s`, and `g` is continuous on `U`, then `f` has derivative `g z`
  at every `z ∈ U` in the closure of `s`.
-/

public section

open Set UniformSpace

/-- Let `f : ℂ → E` be holomorphic on an open set `U` and `g` continuous on `U`. If `f` has
derivative `g w` at every point `w ∈ s`, then `f` has derivative `g z` at every point `z ∈ U` of
the closure of `s`. -/
theorem DifferentiableOn.hasDerivAt_of_mem_closure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {f g : ℂ → E} {U s : Set ℂ} (hf : DifferentiableOn ℂ f U) (hU : IsOpen U)
    (hg : ContinuousOn g U) (h : ∀ w ∈ s, HasDerivAt f (g w) w) {z : ℂ}
    (hzU : z ∈ U) (hzs : z ∈ closure s) : HasDerivAt f (g z) z := by
  -- Pass to the completion, where the derivative of a holomorphic function is continuous.
  let e : E →L[ℂ] Completion E := Completion.toComplL
  have hef : DifferentiableOn ℂ (e ∘ f) U := fun w hw =>
    e.differentiableAt.comp_differentiableWithinAt w (hf w hw)
  have hd : EqOn (_root_.deriv (e ∘ f)) (e ∘ g) (U ∩ closure s) :=
    EqOn.of_subset_closure (s := U ∩ s)
      (fun w hw => (e.hasFDerivAt.comp_hasDerivAt w (h w hw.2)).deriv)
      ((hef.deriv hU).continuousOn.mono inter_subset_left)
      ((e.continuous.comp_continuousOn hg).mono inter_subset_left)
      (inter_subset_inter_right U subset_closure) hU.inter_closure
  have h1 := (hf.differentiableAt (hU.mem_nhds hzU)).hasDerivAt
  have h2 : e (_root_.deriv f z) = e (g z) := by
    rw [← (e.hasFDerivAt.comp_hasDerivAt z h1).deriv]
    exact hd ⟨hzU, hzs⟩
  have h3 : ((_root_.deriv f z : E) : Completion E) = g z := by
    simpa only [e, Completion.coe_toComplL] using h2
  rwa [Completion.coe_injective E h3] at h1
