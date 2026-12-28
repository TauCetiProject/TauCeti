/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Derivatives of translates within a set

Mathlib's `derivWithin_comp_const_add` computes the derivative of `y ↦ f (a + y)` within `s` from
that of `f` within the translated set `a +ᵥ s`. When `f` is differentiable within a larger set `t`,
as for a solution of an evolution equation restarted at a later time, the derivative within `t` can
be used instead (`TauCeti.derivWithin_comp_const_add_of_mapsTo`).
-/

public section

namespace TauCeti

/-- If `y ↦ a + y` maps `s` into `t` and `f` is differentiable within `t` at `a + x`, then the
derivative of `y ↦ f (a + y)` within `s` at a point `x` of unique differentiability is the
derivative of `f` within `t` at `a + x`. -/
theorem derivWithin_comp_const_add_of_mapsTo {𝕜 F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : 𝕜 → F} {s t : Set 𝕜} {a x : 𝕜}
    (hf : DifferentiableWithinAt 𝕜 f t (a + x)) (hs : UniqueDiffWithinAt 𝕜 s x)
    (hst : Set.MapsTo (a + ·) s t) :
    derivWithin (fun y ↦ f (a + y)) s x = derivWithin f t (a + x) := by
  refine (derivWithin.scomp x hf (differentiableWithinAt_id.const_add a) hst).trans ?_
  rw [derivWithin_const_add, derivWithin_id' _ _ hs, one_smul]

end TauCeti
