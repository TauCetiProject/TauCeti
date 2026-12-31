/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of step functions of the integer part

A sequence `f : ℕ → E` defines the step function `t ↦ f ⌊t⌋₊` on the real line, constant on each
interval `[n, n + 1)`. Its integral over the half-line `(k, ∞)` is the tail `∑' j, f (j + k)` of
the series of `f`, when the step function is integrable there. Rescaling such integrals is how
tails of series are compared with integrals, for instance in the discrete form of Karamata's
theorem.

## Main results

* `TauCeti.integral_Ioi_natFloor_eq_tsum`: `∫ t in (k, ∞), f ⌊t⌋₊ = ∑' j, f (j + k)` for
  `t ↦ f ⌊t⌋₊` integrable on `(k, ∞)`.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The integral of the step function `t ↦ f ⌊t⌋₊` over `(k, ∞)` is the tail `∑' j, f (j + k)`,
when the step function is integrable there. -/
theorem integral_Ioi_natFloor_eq_tsum {f : ℕ → E} (k : ℕ)
    (hi : IntegrableOn (fun t : ℝ ↦ f ⌊t⌋₊) (Ioi (k : ℝ))) :
    ∫ t in Ioi (k : ℝ), f ⌊t⌋₊ = ∑' j, f (j + k) := by
  have hs := IntegrableOn.hasSum_setIntegral_Ioc (u := fun j : ℕ ↦ ((j + k : ℕ) : ℝ))
    (by rwa [Nat.zero_add]) (fun i j hij ↦ by dsimp only; gcongr)
    (not_bddAbove_iff.2 fun M ↦ ⟨_, ⟨⌈M⌉₊ + 1, rfl⟩, by
      push_cast; linarith [Nat.le_ceil M, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]⟩)
  rw [Nat.zero_add] at hs
  rw [← hs.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  rw [show ((j + 1 + k : ℕ) : ℝ) = ((j + k : ℕ) : ℝ) + 1 by push_cast; ring,
    ← integral_Ico_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Ico fun t ht ↦ by rw [Nat.floor_eq_on_Ico _ t ht],
    setIntegral_const, Real.volume_real_Ico_of_le (by linarith), add_sub_cancel_left, one_smul]

end TauCeti
