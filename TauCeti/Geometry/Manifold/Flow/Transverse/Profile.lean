/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Continuity of profile increments

A transverse shift or dilation depends on the change in a real profile between the initial
and final time coordinates. `Set.MapsTo.continuousAt_profile_sub` gives joint continuity of
this increment in the initial point and duration using continuity along the segment.
-/

public section

open Set

variable {M : Type*} [TopologicalSpace M] {x : M} {t : ℝ}

/-- Suppose a curve stays in `U` from time zero to time `t` and its time coordinate
advances from `ℓ x` at unit speed. If `ℓ` is continuous at `x` and the profile `Ψ` is continuous
at the time coordinates in `U`, the profile increment is jointly continuous at `(x, s)` for
every duration `s` along the segment. -/
theorem Set.MapsTo.continuousAt_profile_sub {γ : ℝ → M} {U : Set M} {ℓ : M → ℝ} {Ψ : ℝ → ℝ}
    (hγ : MapsTo γ (uIcc 0 t) U) (hℓ : ContinuousAt ℓ x)
    (hclock : ∀ s ∈ uIcc 0 t, ℓ (γ s) = ℓ x + s) (hΨ : ∀ y ∈ U, ContinuousAt Ψ (ℓ y))
    {s : ℝ} (hs : s ∈ uIcc 0 t) :
    ContinuousAt (fun p : M × ℝ ↦ Ψ (ℓ p.1 + p.2) - Ψ (ℓ p.1)) (x, s) := by
  have h₀ : ContinuousAt Ψ (ℓ x) := by
    simpa only [hclock 0 left_mem_uIcc, add_zero] using hΨ _ (hγ left_mem_uIcc)
  have h₁ : ContinuousAt Ψ (ℓ x + s) := by
    simpa only [hclock s hs] using hΨ _ (hγ hs)
  fun_prop
