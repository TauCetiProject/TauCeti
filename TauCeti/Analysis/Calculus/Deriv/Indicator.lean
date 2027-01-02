/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Totalized derivatives of arbitrary indicator cuts

A function selecting between a continuous function `p` and zero near `x` has derivative
at `x` equal to `deriv p x` or zero. No regularity of the selector or of the cut is required:
Mathlib's totalized derivative is zero when differentiability fails. For an indicator this applies
to every set, including its boundary. At a common zero, a nonzero derivative
forces the selector to choose `p` on a punctured neighborhood; a zero derivative gives the
other alternative directly.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- A local selector of a continuous function and zero has totalized derivative equal
to one of their derivatives. No differentiability of the selected branches is assumed. -/
theorem deriv_eq_or_zero_of_eventually_eq_or_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f p : 𝕜 → F} {x : 𝕜}
    (hp : ContinuousAt p x) (h : ∀ᶠ z in 𝓝 x, f z = p z ∨ f z = 0) :
    deriv f x = deriv p x ∨ deriv f x = 0 := by
  by_cases hd : deriv f x = 0
  · exact Or.inr hd
  have hf := differentiableAt_of_deriv_ne_zero hd
  have he : f =ᶠ[𝓝[≠] x] p := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,
      hf.hasDerivAt.eventually_ne (c := 0) hd] with z hz hn
    exact hz.resolve_right hn
  exact Or.inl (((hf.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hp).mp he).deriv_eq)

end TauCeti
