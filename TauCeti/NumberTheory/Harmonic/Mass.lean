/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Positivity

/-!
# Harmonic mass of selected integers

`TauCeti.harmonicMass` sums reciprocals up to a cutoff. It is nonnegative and
monotone in both the selection and the cutoff by `TauCeti.harmonicMass_mono`.
-/

public section

namespace TauCeti

noncomputable section

/-- Reciprocal mass of the positive integers selected by `f` through the inclusive cutoff `m`. -/
def harmonicMass (f : ℕ → Bool) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, if f k then (k : ℝ)⁻¹ else 0

theorem harmonicMass_def (f : ℕ → Bool) (m : ℕ) :
    harmonicMass f m = ∑ k ∈ Finset.Icc 1 m, if f k then (k : ℝ)⁻¹ else 0 := (rfl)

@[simp] theorem harmonicMass_false (m : ℕ) : harmonicMass (fun _ ↦ false) m = 0 := by
  simp [harmonicMass_def]

@[simp] theorem harmonicMass_zero (f : ℕ → Bool) : harmonicMass f 0 = 0 := by
  simp [harmonicMass_def]

@[simp] theorem harmonicMass_singleton (a m : ℕ) :
    harmonicMass (fun k ↦ decide (k = a)) m =
      if a ∈ Finset.Icc 1 m then (a : ℝ)⁻¹ else 0 := by
  simp [harmonicMass_def]

theorem harmonicMass_nonneg (f : ℕ → Bool) (m : ℕ) : 0 ≤ harmonicMass f m := by
  rw [harmonicMass_def]
  exact Finset.sum_nonneg fun _ _ ↦ by split <;> positivity

/-- Only the indicator values inside the smaller interval need to be compared. -/
theorem harmonicMass_mono {f g : ℕ → Bool} {m n : ℕ} (hmn : m ≤ n)
    (hfg : ∀ k ∈ Finset.Icc 1 m, f k → g k) : harmonicMass f m ≤ harmonicMass g n := by
  rw [harmonicMass_def, harmonicMass_def]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hmn)
    (f := fun k ↦ if g k then (k : ℝ)⁻¹ else 0)
    (fun _ _ _ ↦ by split <;> positivity)).trans' ?_
  refine Finset.sum_le_sum fun k hk ↦ ?_
  by_cases hf : f k
  · simp [hf, hfg k hk hf]
  · simp only [ite_eq_right hf]
    split <;> positivity

end

end TauCeti
