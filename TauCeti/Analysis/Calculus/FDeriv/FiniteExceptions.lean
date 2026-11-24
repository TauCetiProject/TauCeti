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
a countable differentiability exception set for the interval. Likewise, a function differentiable
on an open set outside a finite set is differentiable on a punctured neighbourhood of each point
of the open set.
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

/-- A function differentiable on `U \ s`, for an open `U` and a finite `s`, is differentiable at
every point of a punctured neighbourhood of each point of `U`. -/
theorem DifferentiableOn.eventually_differentiableAt_nhdsNE_of_finite {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] {E F : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [T1Space E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {f : E → F} {U s : Set E}
    (h : DifferentiableOn 𝕜 f (U \ s)) (hU : IsOpen U) (hs : s.Finite) {x : E} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝[≠] x, DifferentiableAt 𝕜 f y := by
  have hV : U \ (s \ {x}) ∈ 𝓝 x :=
    (hU.sdiff (hs.sdiff (t := {x})).isClosed).mem_nhds ⟨hx, fun h ↦ h.2 rfl⟩
  filter_upwards [nhdsWithin_le_nhds hV, self_mem_nhdsWithin] with y hy hyx
  exact h.differentiableAt ((hU.sdiff hs.isClosed).mem_nhds ⟨hy.1, fun hys ↦ hy.2 ⟨hys, hyx⟩⟩)
