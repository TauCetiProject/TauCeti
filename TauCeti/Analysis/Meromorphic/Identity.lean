/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.Analysis.Meromorphic.RCLike

/-!
# Identity principles for meromorphic functions

Equality of punctured germs propagates through a preconnected set of meromorphicity, and gives
equality of the values at every point where both functions are continuous.
In particular, a meromorphic function on `ℝ` or `ℂ` with a constant punctured germ is
constant off a discrete set. For functions in meromorphic normal form this also determines the
values, including the canonical value zero at poles. For arbitrary meromorphic representatives
it does not.

The propagation uses Mathlib's
`MeromorphicOn.meromorphicOrderAt_eq_top_of_isPreconnected`, applied to the difference.

Finiteness of the order propagates in the same way, by
`MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected`: a function meromorphic on a
preconnected set that does not vanish on a punctured neighbourhood of one of its points vanishes
only on a discrete subset of it, and a meromorphic function on a preconnected field such as `ℝ` or
`ℂ` that does not vanish near one point vanishes only on a discrete set.
-/

public section

open Filter Set
open scoped Topology

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f g : 𝕜 → E} {U : Set 𝕜} {x y : 𝕜}

/-- Equality of meromorphic punctured germs propagates over a preconnected set. -/
theorem MeromorphicOn.eventuallyEq_of_isPreconnected
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) (hU : IsPreconnected U)
    (hx : x ∈ U) (hy : y ∈ U) (hfg : f =ᶠ[𝓝[≠] x] g) :
    f =ᶠ[𝓝[≠] y] g := by
  rw [eventuallyEq_iff_sub] at hfg ⊢
  exact meromorphicOrderAt_eq_top_iff.mp <|
    (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU hx hy
      (meromorphicOrderAt_eq_top_iff.mpr hfg)

/-- Two functions meromorphic on a preconnected set `U` that agree on a punctured neighbourhood of a
point of `U` have the same value at every point of `U` at which both are continuous. -/
theorem MeromorphicOn.eq_of_isPreconnected
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U) (hU : IsPreconnected U)
    (hx : x ∈ U) (hy : y ∈ U) (hfg : f =ᶠ[𝓝[≠] x] g) (hfy : ContinuousAt f y)
    (hgy : ContinuousAt g y) : f y = g y :=
  ((hfy.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hgy).mp
    (hf.eventuallyEq_of_isPreconnected hg hU hx hy hfg)).eq_of_nhds

/-- For meromorphic normal forms, one punctured germ determines all values on a
preconnected set. -/
theorem MeromorphicNFOn.eqOn_of_isPreconnected
    (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g U) (hU : IsPreconnected U)
    (hx : x ∈ U) (hfg : f =ᶠ[𝓝[≠] x] g) : EqOn f g U := by
  intro y hy
  exact ((hf hy).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds (hg hy) |>.mp
    (hf.meromorphicOn.eventuallyEq_of_isPreconnected hg.meromorphicOn hU hx hy hfg)).eq_of_nhds

/-- A function meromorphic on a preconnected set `U` that does not vanish on a punctured
neighbourhood of a point `x ∈ U` vanishes only on a discrete subset of `U`: its order is finite at
`x`, hence everywhere on `U`. -/
theorem MeromorphicOn.eventually_codiscreteWithin_ne_zero_of_isPreconnected
    (hf : MeromorphicOn f U) (hU : IsPreconnected U) (hx : x ∈ U)
    (h : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0) : ∀ᶠ z in codiscreteWithin U, f z ≠ 0 :=
  hf.eventually_codiscreteWithin_apply_ne_zero fun _ hy ↦
    hf.meromorphicOrderAt_ne_top_of_isPreconnected hU hx hy
      ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hf x hx)).2 h)

/-- A meromorphic function on a preconnected field, such as `ℝ` or `ℂ`, that does not vanish on a
punctured neighbourhood of one point vanishes only on a discrete set. -/
theorem Meromorphic.eventually_codiscrete_ne_zero [PreconnectedSpace 𝕜] (hf : Meromorphic f)
    (h : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0) : ∀ᶠ z in codiscrete 𝕜, f z ≠ 0 :=
  (meromorphicOn_univ.2 hf).eventually_codiscreteWithin_ne_zero_of_isPreconnected
    isPreconnected_univ (mem_univ x) h

end

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {f : 𝕜 → E}

/-- A meromorphic function on `ℝ` or `ℂ` that is equal to `c` on a punctured neighbourhood of
one point is equal to `c` off a discrete set. -/
theorem Meromorphic.eventuallyEq_codiscrete_const {c : E} {z₀ : 𝕜} (hf : Meromorphic f)
    (h : ∀ᶠ z in 𝓝[≠] z₀, f z = c) : f =ᶠ[codiscrete 𝕜] fun _ ↦ c := by
  have h0 := (hf.sub (Meromorphic.const c)).exists_meromorphicOrderAt_eq_top_iff_eventually_zero.1
    ⟨z₀, meromorphicOrderAt_eq_top_iff.2 (h.mono fun z hz ↦ by rw [Pi.sub_apply, hz, sub_self])⟩
  filter_upwards [h0] with z hz
  exact sub_eq_zero.1 hz
