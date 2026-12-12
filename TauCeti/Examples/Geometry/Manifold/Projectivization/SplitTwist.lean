/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Geometry.Manifold.Projectivization.LineBundle.Cohomology.Dimension

/-!
# Twisting `𝒪(-3) ⊕ 𝒪` on the projective line

At twist `n` the two line bundles have degrees `n - 3` and `n`. Their first cohomology
has dimension `max(2 - n, 0)`, so one class survives at `n = 1` and none at `n = 2`.
-/

open CategoryTheory Limits Projectivization TauCeti
open scoped Manifold

/-- The cohomology of the rank-two bundle `𝒪(n-3) ⊕ 𝒪(n)` vanishes exactly when `2 ≤ n`. -/
example (n : ℕ) :
    let k := fun b : Bool ↦ if b then (n : ℤ) - 3 else n
    let H := holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (Bool → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := 1) k).Fiber 1
    Module.finrank ℂ H = 2 - n ∧ (IsZero H ↔ 2 ≤ n) := by
  intro k H
  have h : Module.finrank ℂ H = 2 - n := by
    simp [H, k]
    omega
  refine ⟨h, ⟨fun h₀ ↦ ?_, fun hn ↦ ?_⟩⟩
  · have := ModuleCat.isZero_iff_subsingleton.mp h₀
    have hz : Module.finrank ℂ H = 0 := Module.finrank_zero_of_subsingleton
    omega
  · apply isZero_holomorphicSectionCechCohomology_one_twistSumCore_of_neg_one_le
    intro b
    cases b <;> simp [k]
    omega

/-- The surviving class at the first twist comes from the `𝒪(-2)` summand. -/
example : Module.finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) ℂ
    (twistCore (𝕜 := ℂ) (n := 1) (-2)).Fiber 1) = 1 := by
  simp
