/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Topology.Baire.BaireOne
import TauCeti.Analysis.Calculus.Deriv.Slope

/-!
# Derivatives are of the first Baire class

The derivative of a differentiable function `f : ℝ → E` into a normed space is the pointwise
limit of the continuous difference quotients `n • (f (x + 1 / n) - f x)`, so it is of the first
Baire class. By Baire's continuity theorem `TauCeti.IsBaireOne.setOf_continuousAt_mem_residual`,
its points of continuity form a residual set.

## Main results

* `Differentiable.isBaireOne_deriv`: the derivative of a differentiable function is of the
  first Baire class.
* `Differentiable.setOf_continuousAt_deriv_mem_residual`: the derivative of a differentiable
  function is continuous on a residual set.

## References

* A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995, Exercise (24.17), p. 194.

The difference-quotient approximation follows `CKMA.DifferentiableOn.isBaireOneOn_deriv` in the
`lean-CKMA` project (https://github.com/bjbraams/lean-CKMA), file
`CKMA/Analysis/Real/Baire.lean`.
-/

public section

open Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative of a differentiable function `f : ℝ → E` is of the first Baire class: it is
the pointwise limit of the continuous difference quotients `n • (f (x + 1 / n) - f x)`. -/
theorem Differentiable.isBaireOne_deriv {f : ℝ → E} (hf : Differentiable ℝ f) :
    TauCeti.IsBaireOne (deriv f) := by
  refine TauCeti.isBaireOne_iff.2
    ⟨fun n x ↦ n • (f (x + 1 / n) - f x), fun n ↦ ?_, fun x ↦ ?_⟩
  · have hc := hf.continuous
    fun_prop
  · simpa using (hf x).hasDerivAt.tendsto_nsmul_sub_add_div 1

/-- The derivative of a differentiable function `f : ℝ → E` is continuous on a residual set,
by Baire's continuity theorem. -/
theorem Differentiable.setOf_continuousAt_deriv_mem_residual {f : ℝ → E}
    (hf : Differentiable ℝ f) : {x | ContinuousAt (deriv f) x} ∈ residual ℝ :=
  hf.isBaireOne_deriv.setOf_continuousAt_mem_residual
