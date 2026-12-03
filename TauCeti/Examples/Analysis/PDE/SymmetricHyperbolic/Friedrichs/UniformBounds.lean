/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.Friedrichs.UniformBounds
import TauCeti.Examples.Analysis.PDE.SymmetricHyperbolic.Friedrichs.DifferenceQuotient

/-!
# Checks for the uniform bounds of Friedrichs' scheme

* **Constant coefficients, `B = 0`, `F = 0`.** `D₊^α` commutes with the scheme, so the iterates of
  `D₊^α u⁰` are the difference quotients `D₊^α u^m`, and under the CFL condition
  `‖D₊^α u^m‖_h ≤ ‖D₊^α u⁰‖_h` exactly, for every multi-index `α`; summing,
  `E_r(u^m) ≤ E_r(u⁰)` with constant `1`.
* The discrete norm of order `0` is the discrete norm; in two directions `e₀` has order at most
  `1` and `(1, 1)` does not.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid.Examples

/-- For constant coefficients with `B = 0` and `F = 0`, `D₊^α` commutes with the iterates. -/
theorem fwdQuotPow_friedrichsIter_const
    {n N : ℕ} (h k : ℝ) (α : Fin n → ℕ) (A : Fin n → Matrix (Fin N) (Fin N) ℝ)
    (u₀ : State n N) (m : ℕ) :
    fwdQuotPow h α (friedrichsIter h k (fun _ i _ ↦ A i) 0 0 u₀ m) =
      friedrichsIter h k (fun _ i _ ↦ A i) 0 0 (fwdQuotPow h α u₀) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := fwdQuotPow_friedrichsStep_const h k α A 0 0
      (friedrichsIter h k (fun _ i _ ↦ A i) 0 0 u₀ m)
    simp only [map_zero] at this
    simp only [friedrichsIter_succ, Pi.zero_apply, ← ih]
    exact this

/-- **Constant coefficients, `B = 0`, `F = 0`.** Under the CFL condition,
`‖D₊^α u^m‖_h ≤ ‖D₊^α u⁰‖_h` for every multi-index `α`. -/
example {n N : ℕ} {h k : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {A : Fin n → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i, (A i).IsSymm)
    (hcfl : ∀ i (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (A i *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (α : Fin n → ℕ) (u₀ : State n N) (m : ℕ) :
    gridNorm h (fwdQuotPow h α (friedrichsIter h k (fun _ i _ ↦ A i) 0 0 u₀ m)) ≤
      gridNorm h (fwdQuotPow h α u₀) := by
  rw [fwdQuotPow_friedrichsIter_const]
  have := gridNorm_friedrichsIter_le (L := 0) (M := 0) (b := 0) hh hk hn (fun _ i _ ↦ hsymm i)
    (fun _ i _ ↦ hcfl i) le_rfl (fun _ _ _ _ ↦ by simp) le_rfl (fun _ _ _ ↦ by simp) 0
    (fwdQuotPow h α u₀) m
  simpa using this

/-- **Constant coefficients, `B = 0`, `F = 0`.** Summing over `|α| ≤ r`, the discrete norm of
order `r` does not increase: `E_r(u^m) ≤ E_r(u⁰)`. -/
example {n N : ℕ} {h k : ℝ} (hh : 0 < h) (hk : 0 ≤ k) (hn : n ≠ 0)
    {A : Fin n → Matrix (Fin N) (Fin N) ℝ} (hsymm : ∀ i, (A i).IsSymm)
    (hcfl : ∀ i (ξ : Fin N → ℝ), n * (k / h) * |ξ ⬝ᵥ (A i *ᵥ ξ)| ≤ ξ ⬝ᵥ ξ)
    (r : ℕ) (u₀ : State n N) (m : ℕ) :
    higherGridNorm h r (friedrichsIter h k (fun _ i _ ↦ A i) 0 0 u₀ m) ≤
      higherGridNorm h r u₀ := by
  rw [higherGridNorm_def, higherGridNorm_def]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  rw [fwdQuotPow_friedrichsIter_const]
  have := gridNorm_friedrichsIter_le (L := 0) (M := 0) (b := 0) hh hk hn (fun _ i _ ↦ hsymm i)
    (fun _ i _ ↦ hcfl i) le_rfl (fun _ _ _ _ ↦ by simp) le_rfl (fun _ _ _ ↦ by simp) 0
    (fwdQuotPow h α u₀) m
  simpa using this

/-- The discrete norm of order `0` is the discrete norm. -/
example {n N : ℕ} (h : ℝ) (v : State n N) : higherGridNorm h 0 v = gridNorm h v :=
  higherGridNorm_zero h v

/-- In two directions, `e₀` has order at most `1` and `(1, 1)` does not. -/
example : Pi.single 0 1 ∈ multiIndicesLE 2 1 ∧ (fun _ ↦ 1) ∉ multiIndicesLE 2 1 := by
  simp

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
