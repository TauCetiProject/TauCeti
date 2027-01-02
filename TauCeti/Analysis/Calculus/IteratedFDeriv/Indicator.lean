/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Iterated derivatives of indicators

At a point of which `s` is a neighbourhood, every iterated derivative of `s.indicator g` is that of
`g` (`TauCeti.iteratedFDeriv_indicator_of_mem_nhds`).

Away from its endpoint `a`, the indicator of `(a, ∞)` times a constant is locally constant
(`TauCeti.indicator_Ioi_const_eventuallyEq`). On the real line it is therefore smooth off `a`
(`TauCeti.contDiffOn_indicator_Ioi`), and its iterated derivatives of positive order vanish there
(`TauCeti.iteratedFDeriv_indicator_Ioi`).
-/

public section

open Set Filter
open scoped Topology

namespace TauCeti

/-- Away from `a`, the indicator of `(a, ∞)` times a constant is locally constant. -/
theorem indicator_Ioi_const_eventuallyEq {α M : Type*} [TopologicalSpace α] [LinearOrder α]
    [OrderClosedTopology α] [Zero M] {a x : α} (hx : x ≠ a) (c : M) :
    (Ioi a).indicator (fun _ ↦ c) =ᶠ[𝓝 x] fun _ ↦ (Ioi a).indicator (fun _ ↦ c) x := by
  rcases hx.lt_or_gt with hx | hx
  · filter_upwards [Iio_mem_nhds hx] with y hy
    rw [indicator_of_notMem (notMem_Ioi.2 hy.le), indicator_of_notMem (notMem_Ioi.2 hx.le)]
  · filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [indicator_of_mem hy, indicator_of_mem (mem_Ioi.2 hx)]

/-- At a point of which `s` is a neighbourhood, every iterated derivative of `s.indicator g` is
that of `g`. -/
theorem iteratedFDeriv_indicator_of_mem_nhds {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Set E} {g : E → F} {x : E} (hs : s ∈ 𝓝 x) (k : ℕ) :
    iteratedFDeriv 𝕜 k (s.indicator g) x = iteratedFDeriv 𝕜 k g x :=
  (EventuallyEq.iteratedFDeriv 𝕜 (eventually_of_mem hs
    fun _ hy ↦ indicator_of_mem hy g) k).eq_of_nhds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The indicator of `(a, ∞)` times a constant is smooth, indeed analytic, away from `a`. -/
theorem contDiffOn_indicator_Ioi {a : ℝ} (c : E) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n ((Ioi a).indicator fun _ ↦ c) {a}ᶜ := fun _ hξ ↦
  (contDiffAt_const.congr_of_eventuallyEq
    (indicator_Ioi_const_eventuallyEq hξ c)).contDiffWithinAt

/-- Away from `a`, every derivative of positive order of the indicator of `(a, ∞)` times a
constant vanishes. -/
theorem iteratedFDeriv_indicator_Ioi {a : ℝ} (c : E) {k : ℕ} (hk : k ≠ 0) {ξ : ℝ} (hξ : ξ ≠ a) :
    iteratedFDeriv ℝ k ((Ioi a).indicator fun _ ↦ c) ξ = 0 := by
  rw [((indicator_Ioi_const_eventuallyEq hξ c).iteratedFDeriv ℝ k).eq_of_nhds,
    iteratedFDeriv_const_of_ne hk]
  rfl

end TauCeti
