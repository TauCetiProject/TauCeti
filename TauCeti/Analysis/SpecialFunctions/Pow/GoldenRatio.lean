/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Golden-ratio growth of a two-step product recursion

A nonnegative real sequence with `u (k + 2) ≤ u k * u (k + 1)` is bounded by `E ^ (φ ^ k)`, where
`φ` is the golden ratio and `E = max (u 0) (u 1 ^ (1 / φ))`. Such recursions arise as error
recursions of iterative methods using two previous iterates, such as the secant method. When
`E < 1`, the bound gives (R-)order of convergence at least `φ`.

## Main results

* `TauCeti.le_rpow_goldenRatio_pow_of_le_mul`: `u k ≤ max (u 0) (u 1 ^ (1 / φ)) ^ (φ ^ k)`.

The statement and proof are adapted from the Lean project `lean-NASC`
(https://github.com/bjbraams/lean-NASC), file `NASC/NonlinearEquations/Scalar.lean`
(`le_rpow_pow_goldenRatio_of_mul_rec`).
-/

public section

open scoped goldenRatio

namespace TauCeti

/-- **Golden-ratio growth of a two-step product recursion.** If `0 ≤ u k` and
`u (k + 2) ≤ u k * u (k + 1)` for every `k`, then `u k ≤ E ^ (φ ^ k)` for every `k`, where `φ` is
the golden ratio and `E = max (u 0) (u 1 ^ (1 / φ))`. -/
theorem le_rpow_goldenRatio_pow_of_le_mul {u : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hrec : ∀ k, u (k + 2) ≤ u k * u (k + 1)) (k : ℕ) :
    u k ≤ max (u 0) (u 1 ^ (1 / φ)) ^ (φ ^ k) := by
  have hE : 0 ≤ max (u 0) (u 1 ^ (1 / φ)) := (hu 0).trans (le_max_left _ _)
  -- Induction on `k` in steps of two, with `φ ^ (k + 2) = φ ^ k + φ ^ (k + 1)` from `φ² = φ + 1`.
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := Real.rpow_le_rpow (Real.rpow_nonneg (hu 1) (1 / φ)) (le_max_right (u 0) _)
      Real.goldenRatio_pos.le
    rw [← Real.rpow_mul (hu 1), one_div_mul_cancel Real.goldenRatio_ne_zero, Real.rpow_one] at h
    rwa [pow_one]
  | more k h₀ h₁ =>
    calc u (k + 2) ≤ u k * u (k + 1) := hrec k
      _ ≤ _ * _ := mul_le_mul h₀ h₁ (hu _) (Real.rpow_nonneg hE _)
      _ = max (u 0) (u 1 ^ (1 / φ)) ^ (φ ^ k + φ ^ (k + 1)) := (Real.rpow_add' hE (by
        positivity)).symm
      _ = _ := by rw [pow_add φ k 2, Real.goldenRatio_sq, pow_succ]; ring_nf

end TauCeti
