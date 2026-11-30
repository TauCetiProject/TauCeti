/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Group.Star
public import TauCeti.Analysis.Normed.Ring.Completion

/-!
# The C⋆-identity on completions

The C⋆-identity `‖x⋆ * x‖ = ‖x‖ * ‖x‖` extends by continuity from a seminormed ⋆-ring to its
completion (`UniformSpace.Completion.cstarRing`). Completing a ⋆-algebra in a C⋆-seminorm, such as
the full crossed-product seminorm on a twisted convolution algebra, therefore gives a C⋆-ring.
Together with `UniformSpace.Completion.instNonUnitalNormedRing`,
`UniformSpace.Completion.instNormedStarGroup`, and `UniformSpace.Completion.instStarRing` from
`TauCeti.Analysis.Normed.Ring.Completion`, `TauCeti.Analysis.Normed.Group.Star`, and
`TauCeti.Topology.Algebra.UniformRing`, this supplies the Banach ⋆-algebra and C⋆-algebra structure
on completions of seminormed ⋆-algebras.

## Main results

* `UniformSpace.Completion.cstarRing`: the completion of a seminormed ⋆-ring whose seminorm
  satisfies the C⋆-identity is a C⋆-ring.
-/

public section

open UniformSpace

/-- **The completion of a seminormed ⋆-ring satisfying the C⋆-identity is a C⋆-ring.** The
inequality `‖x‖ * ‖x‖ ≤ ‖star x * x‖` on `E` passes to the completion by continuity. This is not an
instance because `CStarRing` is only defined for normed rings, so the hypothesis cannot be stated
as a class on the seminormed ring `E`. -/
theorem UniformSpace.Completion.cstarRing {E : Type*} [NonUnitalSeminormedRing E] [StarRing E]
    [NormedStarGroup E] (h : ∀ x : E, ‖x‖ * ‖x‖ ≤ ‖star x * x‖) : CStarRing (Completion E) where
  norm_mul_self_le x := by
    induction x using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a =>
      simpa only [← Completion.coe_star, ← Completion.coe_mul', Completion.norm_coe] using h a
