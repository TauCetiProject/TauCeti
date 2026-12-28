/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Algebra.Order.Floor.UniformMesh

/-!
# Integrals of uniform step functions

For a sequence `f` in a real Banach space, the step function `t ↦ f ⌊t / h⌋₊` takes the value `f n`
on the cell `[n * h, (n + 1) * h)`. Its integral over the first `N` cells is `h` times the sum of
the first `N` terms.

## Main results

* `TauCeti.intervalIntegral_floor_div`: `∫ t in 0..N * h, f ⌊t / h⌋₊ = h • ∑ n ∈ range N, f n`.
-/

public section

open Finset Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Integral of a uniform step function.** The integral of `t ↦ f ⌊t / h⌋₊` over `[0, N * h]` is
`h` times the sum of the first `N` terms of `f`. No sign condition on `h` is needed: for `h < 0`
both sides change sign, and for `h = 0` both vanish. -/
theorem intervalIntegral_floor_div (f : ℕ → E) (h : ℝ) (N : ℕ) :
    ∫ t in (0 : ℝ)..N * h, f ⌊t / h⌋₊ = h • ∑ n ∈ range N, f n := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hle (n : ℕ) : (n : ℝ) ≤ (n + 1 : ℕ) := Nat.cast_le.2 n.le_succ
  -- On each unit cell the integrand is constant.
  have hcell (n : ℕ) : EqOn (fun _ ↦ f n) (fun x : ℝ ↦ f ⌊x⌋₊) (uIoo (n : ℝ) (n + 1 : ℕ)) := by
    intro x hx
    rw [uIoo_of_le (hle n)] at hx
    have hfloor : ⌊x / 1⌋₊ = n :=
      floor_div_eq_of_mem_Ico one_pos (by simpa using Ioo_subset_Ico_self hx)
    simpa using congrArg f hfloor.symm
  rw [intervalIntegral.integral_comp_div (fun x ↦ f ⌊x⌋₊) hh, zero_div, mul_div_cancel_right₀ _ hh,
    ← Nat.cast_zero, ← intervalIntegral.sum_integral_adjacent_intervals (a := fun n : ℕ ↦ (n : ℝ))
      fun n _ ↦ intervalIntegrable_const.congr_uIoo (hcell n)]
  refine congrArg _ (sum_congr rfl fun n _ ↦ ?_)
  rw [← intervalIntegral.integral_congr_uIoo (hcell n)]
  simp

end TauCeti
