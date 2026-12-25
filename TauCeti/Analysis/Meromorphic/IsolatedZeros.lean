/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Isolated zeros of meromorphic functions

A function meromorphic at `x` has, at every point of a punctured neighbourhood of `x`, meromorphic
order `0` or `⊤` (`MeromorphicAt.eventually_meromorphicOrderAt_eq_zero_or_top`): either it
vanishes on a punctured neighbourhood of `x`, or it is continuous and nonzero at all nearby points.
So the points of nonzero finite order (the zeros and poles) of a function meromorphic at `x` do not
accumulate at `x`.

## Codiscrete logarithmic product splitting

By `MeromorphicOn.codiscreteWithin_setOfPred_ne_zero`, two meromorphic functions `f, g : 𝕜 → 𝕜` of
finite meromorphic order on `U` are nonzero (and finite) off a discrete subset of `U`. Outside that
discrete subset, `Real.log ‖f z * g z‖ = Real.log ‖f z‖ + Real.log ‖g z‖`, so
`Real.log ‖f z‖ + Real.posLog ‖g z‖` agrees along `codiscreteWithin U` with
`max (Real.log ‖f z‖) (Real.log ‖f z * g z‖)`.
-/

public section

open Filter
open scoped Topology

/-- Near a point where `f` is meromorphic, every other point has meromorphic order `0` or `⊤`:
either `f` vanishes on a punctured neighbourhood of `x`, or it is continuous and nonzero at all
nearby points.

This is the pointwise form of Mathlib's
`MeromorphicOn.codiscreteWithin_setOfPred_meromorphicOrderAt_eq_zero_or_top`
(`Mathlib/Analysis/Meromorphic/Order.lean`), whose proof it follows. -/
theorem MeromorphicAt.eventually_meromorphicOrderAt_eq_zero_or_top
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {x : 𝕜} (hf : MeromorphicAt f x) :
    ∀ᶠ y in 𝓝[≠] x, meromorphicOrderAt f y = 0 ∨ meromorphicOrderAt f y = ⊤ := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h | h
  · -- `f` vanishes on a punctured neighbourhood of `x`, which is a neighbourhood of each of its
    -- points.
    filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_iff.mp h).eventually_nhds,
      self_mem_nhdsWithin] with y hy hyx
    refine .inr (meromorphicOrderAt_eq_top_iff.mpr (nhdsWithin_le_nhds ?_))
    filter_upwards [hy, eventually_ne_nhds hyx] with z hz hzx using hz hzx
  · -- At a nearby point where `f` is meromorphic, it is continuous, hence analytic, and nonzero.
    filter_upwards [hf.eventually_continuousAt, h] with y hy hy0
    by_cases hm : MeromorphicAt f y
    · have hya := hm.analyticAt hy
      simp [hya.meromorphicOrderAt_eq, hya.analyticOrderAt_eq_zero.mpr hy0]
    · exact .inl (meromorphicOrderAt_of_not_meromorphicAt hm)

/-- For meromorphic functions `f, g : 𝕜 → 𝕜` of finite meromorphic order on `U`, off a discrete
subset of `U` (where neither vanishes nor has a pole), `log ‖f z‖ + log⁺ ‖g z‖` agrees with
`max (log ‖f z‖) (log ‖f z * g z‖)`. -/
theorem MeromorphicOn.eventuallyEq_codiscreteWithin_log_norm_add_posLog
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] {U : Set 𝕜} {f g : 𝕜 → 𝕜}
    (hf : MeromorphicOn f U) (hg : MeromorphicOn g U)
    (hord_f : ∀ u ∈ U, meromorphicOrderAt f u ≠ ⊤)
    (hord_g : ∀ u ∈ U, meromorphicOrderAt g u ≠ ⊤) :
    ((fun z ↦ Real.log ‖f z‖) + fun z ↦ Real.posLog ‖g z‖) =ᶠ[codiscreteWithin U]
      fun z ↦ max (Real.log ‖f z‖) (Real.log ‖f z * g z‖) := by
  filter_upwards [hf.codiscreteWithin_setOfPred_ne_zero hord_f,
    hg.codiscreteWithin_setOfPred_ne_zero hord_g] with z hzf hzg
  simp [Pi.add_apply, Real.posLog_apply, add_max, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hzf) (norm_ne_zero_iff.mpr hzg)]

example {𝕜 : Type*} [NontriviallyNormedField 𝕜] (U : Set 𝕜) :
    ((fun z : 𝕜 ↦ Real.log ‖(fun _ ↦ (1 : 𝕜)) z‖) +
      fun z ↦ Real.posLog ‖(fun _ ↦ (1 : 𝕜)) z‖) =ᶠ[codiscreteWithin U]
      fun z ↦ max (Real.log ‖(fun _ ↦ (1 : 𝕜)) z‖)
        (Real.log ‖(fun _ ↦ (1 : 𝕜)) z * (fun _ ↦ (1 : 𝕜)) z‖) := by
  have hord : ∀ u ∈ U, meromorphicOrderAt (fun _ : 𝕜 ↦ (1 : 𝕜)) u ≠ ⊤ := fun u _ ↦ by
    rw [analyticAt_const.meromorphicOrderAt_eq,
      analyticAt_const.analyticOrderAt_eq_zero.mpr one_ne_zero]
    simp
  exact analyticOnNhd_const.meromorphicOn.eventuallyEq_codiscreteWithin_log_norm_add_posLog
    analyticOnNhd_const.meromorphicOn hord hord
