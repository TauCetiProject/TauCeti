/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Defs
import Mathlib.Analysis.Real.Sqrt

/-!
# Suprema of nonnegative reals that almost dominate their shifts

If a family `φ : ι → ℝ≥0` and a self-map `σ` of `ι` satisfy
`φ x ≤ max (φ (σ x)) (ρ · ⨆ y, φ y)` for all `x`, with `ρ < 1`, then
`(⨆ y, φ y) ^ 2 ≤ ⨆ x, φ x · φ (σ x)` (`NNReal.iSup_sq_le_of_le_max`). This is the last step of
an ultrametric argument: the values of `φ` not controlled by their shifts are a fraction `ρ` of the
supremum, so they cannot attain it. No boundedness is assumed: an unbounded family has supremum
`0` in `ℝ≥0`.
-/

public section

open scoped NNReal

namespace NNReal

/-- If `φ x ≤ max (φ (σ x)) (ρ · ⨆ y, φ y)` for every `x`, with `ρ < 1`, then
`(⨆ y, φ y) ^ 2 ≤ ⨆ x, φ x · φ (σ x)`. -/
theorem iSup_sq_le_of_le_max {ι : Sort*} {φ : ι → ℝ≥0} {σ : ι → ι} {ρ : ℝ≥0} (hρ : ρ < 1)
    (h_le : ∀ x, φ x ≤ max (φ (σ x)) (ρ * ⨆ y, φ y)) :
    (⨆ y, φ y) ^ 2 ≤ ⨆ x, φ x * φ (σ x) := by
  cases isEmpty_or_nonempty ι
  · simp
  -- an unbounded `φ` has supremum `0`, and a bound `K` on `φ` bounds the products by `K * K`
  by_cases hφ : BddAbove (Set.range φ)
  swap
  · simp [NNReal.iSup_of_not_bddAbove hφ]
  obtain ⟨K, hK⟩ := hφ
  have hS : BddAbove (Set.range fun x ↦ φ x * φ (σ x)) := by
    refine ⟨K * K, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact mul_le_mul' (hK ⟨x, rfl⟩) (hK ⟨σ x, rfl⟩)
  set M := ⨆ y, φ y
  set S := ⨆ x, φ x * φ (σ x)
  -- every value of `φ` is at most `max (√S) (ρ M)`
  have h_step (x : ι) : φ x ≤ max (NNReal.sqrt S) (ρ * M) := by
    rcases le_max_iff.mp (h_le x) with hle | hle
    · refine le_max_of_le_left (NNReal.le_sqrt_iff_sq_le.mpr ?_)
      calc φ x ^ 2 = φ x * φ x := sq _
        _ ≤ φ x * φ (σ x) := by gcongr
        _ ≤ S := le_ciSup hS x
    · exact le_max_of_le_right hle
  -- and `M ≤ ρ M` forces `M = 0`
  rcases le_max_iff.mp (ciSup_le h_step) with hle | hle
  · exact NNReal.le_sqrt_iff_sq_le.mp hle
  · have hM0 : M = 0 := by
      by_contra hM0
      exact (mul_lt_of_lt_one_left (pos_iff_ne_zero.mpr hM0) hρ).not_ge hle
    simp [hM0]

end NNReal
