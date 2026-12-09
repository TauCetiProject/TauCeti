/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Derivatives of indicators along curves

Cutting a function `f` off outside a set `s` does not change the derivative of `f ∘ g` at a point
that `g` maps into the interior of `s`, when `g` is continuous there: the cut-off agrees with `f`
near such a point (`TauCeti.deriv_indicator_comp_of_mem_nhds`). No differentiability of `f` is
needed. In particular, extending a function on an open set by zero keeps its partial derivatives
on that set.
-/

public section

open scoped Topology

namespace TauCeti

/-- **Derivative of an indicator along a curve.** If `s` is a neighbourhood of `g x` and `g` is
continuous at `x`, cutting `f` off outside `s` does not change the derivative of `f ∘ g` at `x`. -/
theorem deriv_indicator_comp_of_mem_nhds {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} {f : E → F} {g : 𝕜 → E} {x : 𝕜} (hs : s ∈ 𝓝 (g x)) (hg : ContinuousAt g x) :
    deriv (fun t ↦ s.indicator f (g t)) x = deriv (fun t ↦ f (g t)) x := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hg.preimage_mem_nhds hs] with t ht
  exact Set.indicator_of_mem (s := s) ht f

end TauCeti
