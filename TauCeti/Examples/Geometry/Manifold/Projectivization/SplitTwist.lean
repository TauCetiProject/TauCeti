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

/-- The first cohomology of `𝒪(n-3) ⊕ 𝒪(n)` has dimension `2 - n` and vanishes exactly
when `2 ≤ n`. -/
example (n : ℕ) :
    let k := fun b : Bool ↦ if b then (n : ℤ) - 3 else n
    let H := holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) (Bool → ℂ)
      (twistSumCore (𝕜 := ℂ) (n := 1) k).Fiber 1
    Module.finrank ℂ H = 2 - n ∧ (IsZero H ↔ 2 ≤ n) := by
  intro k H
  have h : Module.finrank ℂ H = 2 - n := by
    simp [H, k]
    omega
  rw [ModuleCat.isZero_iff_subsingleton, ← Module.finrank_zero_iff (R := ℂ), h]
  exact ⟨rfl, Nat.sub_eq_zero_iff_le⟩

/-- The surviving class at the first twist comes from the `𝒪(-2)` summand. -/
example : Module.finrank ℂ (holomorphicSectionCechCohomology 𝓘(ℂ, Fin 1 → ℂ) ℂ
    (twistCore (𝕜 := ℂ) (n := 1) (-2)).Fiber 1) = 1 := by
  simp
