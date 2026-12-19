/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Order
import Mathlib.Basic.Finite.Prod

/-!
# Uniform bounds on finite families of integers

A single natural number bounds the difference of any two values of a finite family.
-/

namespace TauCeti

/-- A natural number bounds all differences of slopes on a finite index type. -/
public theorem exists_slope_gap_bound {ι : Type*} [Finite ι] (μ : ι → ℤ) :
    ∃ N : ℕ, ∀ i j, μ j - μ i ≤ N := by
  obtain ⟨N, hbound⟩ := Finite.exists_le fun p : ι × ι ↦ (μ p.2 - μ p.1).toNat
  exact ⟨N, fun i j ↦ (Int.self_le_toNat _).trans (Int.ofNat_le.mpr (hbound (i, j)))⟩

end TauCeti
