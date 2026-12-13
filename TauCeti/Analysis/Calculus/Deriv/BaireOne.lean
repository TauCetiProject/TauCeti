/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Topology.Baire.BaireOne
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Derivatives are of the first Baire class

The derivative of a differentiable function `f : 𝕜 → E` on a nontrivially normed field, with
values in a normed space, is the pointwise limit of the continuous difference quotients
`(c ^ n)⁻¹ • (f (x + c ^ n) - f x)`, for any `c` with `0 < ‖c‖ < 1`, so it is of the first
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

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The derivative of a differentiable function `f : 𝕜 → E` is of the first Baire class: it is
the pointwise limit of the continuous difference quotients `(c ^ n)⁻¹ • (f (x + c ^ n) - f x)`,
where `0 < ‖c‖ < 1`. -/
theorem Differentiable.isBaireOne_deriv {f : 𝕜 → E} (hf : Differentiable 𝕜 f) :
    TauCeti.IsBaireOne (deriv f) := by
  obtain ⟨c, hc0, hc1⟩ := NormedField.exists_norm_lt_one 𝕜
  -- the increments `c ^ n` are nonzero and tend to `0`
  have hstep : Tendsto (fun n : ℕ ↦ c ^ n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc1,
      Eventually.of_forall fun n ↦ pow_ne_zero n (norm_pos_iff.1 hc0)⟩
  refine TauCeti.isBaireOne_iff.2 ⟨fun n x ↦ (c ^ n)⁻¹ • (f (x + c ^ n) - f x), fun n ↦ ?_,
    fun x ↦ (hf x).hasDerivAt.tendsto_slope_zero.comp hstep⟩
  have hc := hf.continuous
  fun_prop

/-- The derivative of a differentiable function `f : 𝕜 → E` is continuous on a residual set,
by Baire's continuity theorem. -/
theorem Differentiable.setOf_continuousAt_deriv_mem_residual {f : 𝕜 → E}
    (hf : Differentiable 𝕜 f) : {x | ContinuousAt (deriv f) x} ∈ residual 𝕜 :=
  hf.isBaireOne_deriv.setOf_continuousAt_mem_residual
