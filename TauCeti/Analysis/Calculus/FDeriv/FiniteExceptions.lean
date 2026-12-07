/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Differentiability away from finitely many exceptions

A function that is differentiable on a closed interval outside a finite exceptional set is
differentiable at every interior point outside that set. In particular, it supplies
a countable differentiability exception set for the interval. A function differentiable on a
punctured neighbourhood of a point is differentiable at every point of a punctured neighbourhood of
it (`DifferentiableOn.eventually_differentiableAt_nhdsNE`); in particular so is a function
differentiable on a neighbourhood of the point outside a finite set.
-/

public section

open Filter Set Topology

/-- Differentiability on a closed interval outside a finite set supplies a countable
differentiability exception set in the interior of the interval. -/
theorem DifferentiableOn.exists_countable_differentiableAt_of_finite
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {a b : ℝ} {f : ℝ → E}
    {s : Set ℝ} (h : DifferentiableOn ℝ f (Icc a b \ s)) (hs : s.Finite) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ t ∈ Ioo a b \ S, DifferentiableAt ℝ f t := by
  refine ⟨s, hs.countable, fun t ht ↦ ?_⟩
  exact h.differentiableAt (Filter.sdiff_mem (Icc_mem_nhds ht.1.1 ht.1.2)
    (hs.isClosed.isOpen_compl.mem_nhds ht.2))

/-- A function differentiable on a punctured neighbourhood of `x` is differentiable at every point
of a punctured neighbourhood of `x`. -/
theorem DifferentiableOn.eventually_differentiableAt_nhdsNE {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E F : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [T1Space E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {s : Set E} {x : E}
    (h : DifferentiableOn 𝕜 f s) (hs : s ∈ 𝓝[≠] x) :
    ∀ᶠ y in 𝓝[≠] x, DifferentiableAt 𝕜 f y :=
  (eventually_nhdsNE_eventually_nhds_iff.2 hs).mono fun _ hy ↦ h.differentiableAt hy

/-- A function differentiable on `U \ s`, for a neighbourhood `U` of `x` and a finite `s`, is
differentiable at every point of a punctured neighbourhood of `x`. -/
theorem DifferentiableOn.eventually_differentiableAt_nhdsNE_of_finite {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E F : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [T1Space E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {U s : Set E}
    {x : E} (h : DifferentiableOn 𝕜 f (U \ s)) (hU : U ∈ 𝓝 x) (hs : s.Finite) :
    ∀ᶠ y in 𝓝[≠] x, DifferentiableAt 𝕜 f y := by
  refine h.eventually_differentiableAt_nhdsNE ?_
  have hx : (s \ {x})ᶜ ∈ 𝓝 x := (hs.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl
  filter_upwards [nhdsWithin_le_nhds hU, nhdsWithin_le_nhds hx, self_mem_nhdsWithin]
    with y hyU hy hyx
  exact ⟨hyU, fun hys ↦ hy ⟨hys, hyx⟩⟩
