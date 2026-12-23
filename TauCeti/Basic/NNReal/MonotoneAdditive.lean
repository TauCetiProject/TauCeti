/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.NNReal.Defs
import TauCeti.Analysis.SpecialFunctions.Pow.NatScaling

/-!
# Monotone additive functions on `ℝ≥0`

A monotone function `f : ℝ≥0 → ℝ` with `f (s + t) = f s + f t` is linear, `f t = t * f 1`. This is
the monotone case of Cauchy's functional equation. It identifies a quantity of a process with
stationary independent increments that adds up along time and grows with time, such as the
variance of a Lévy process at time `t`, as `t` times its value at time `1`.
-/

public section

open scoped NNReal

/-- A monotone additive function `f : ℝ≥0 → ℝ` is linear: `f t = t * f 1`. -/
theorem Monotone.apply_eq_mul_of_map_add {f : ℝ≥0 → ℝ} (hf : Monotone f)
    (hadd : ∀ s t, f (s + t) = f s + f t) (t : ℝ≥0) : f t = t * f 1 := by
  have hf0 : f 0 = 0 := by simpa using hadd 0 0
  rcases eq_or_ne t 0 with rfl | ht
  · simp [hf0]
  -- As an additive map, `f` commutes with multiplication by natural numbers.
  let F : ℝ≥0 →+ ℝ := ⟨⟨f, hf0⟩, hadd⟩
  have hmul (n : ℕ) (s : ℝ≥0) : f (n * s) = n * f s := by
    simpa [F] using map_nsmul F n s
  have h := MonotoneOn.apply_eq_mul_of_map_natCast_mul (H := fun y ↦ f y.toNNReal)
    (fun x _ y _ hxy ↦ hf (Real.toNNReal_mono hxy))
    (fun n _ y _ ↦ by rw [Real.toNNReal_mul n.cast_nonneg, Real.toNNReal_natCast, hmul])
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
  simpa using h
