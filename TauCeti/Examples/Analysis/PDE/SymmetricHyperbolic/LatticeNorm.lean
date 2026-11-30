/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SymmetricHyperbolic.LatticeNorm
import Mathlib.Tactic.FinCases

/-!
# Checks for summation by parts and the matrix Leibniz rule on the lattice

The Checks of TauCetiRoadmap `SymmetricHyperbolicSystems` §3.1 in one dimension with one
component, `e = (1)` the unit direction:

* `v = w = δ₀`: `⟪D₊ v, w⟫_h = -1 = -⟪v, D₋ w⟫_h`;
* `a(j) = j • 1` and `v = δ₁`: `D₊(a v)(0) = h⁻¹`, and in the Leibniz rule the first factor is
  `a(1) = 1`; evaluating it at `0` instead would give `0`.
-/

public section

open Matrix

namespace TauCeti.SymmetricHyperbolic.LatticeGrid.Examples

/-- The unit direction of the one-dimensional lattice. -/
def e : Fin 1 → ℤ := fun _ ↦ 1

/-- The unit state at a lattice point, with one component. -/
noncomputable def δ (k : ℤ) : State 1 1 := Finsupp.single (fun _ ↦ k) fun _ ↦ 1

/-- Forward summation by parts for `v = w = δ₀`: `⟪D₊ δ₀, δ₀⟫_h = -1`. -/
theorem gridPairing_fwdQuot_δ_zero {h : ℝ} (hh : h ≠ 0) :
    gridPairing h (fwdQuot h e (δ 0)) (δ 0) = -1 := by
  rw [gridPairing_fwdQuot_left, gridPairing_def, δ]
  simp only [Finsupp.sum_single_index, zero_dotProduct]
  have : (fun _ : Fin 1 ↦ (0 : ℤ)) - e ≠ fun _ ↦ 0 := fun h0 ↦ by
    simpa [e] using congrFun h0 0
  simp [this, hh, dotProduct]

/-- Backward side of the same Check: `-⟪δ₀, D₋ δ₀⟫_h = -1`. -/
theorem neg_gridPairing_δ_zero_bwdQuot {h : ℝ} (hh : h ≠ 0) :
    -gridPairing h (δ 0) (bwdQuot h e (δ 0)) = -1 := by
  rw [gridPairing_def, δ]
  simp only [Finsupp.sum_single_index, zero_dotProduct]
  have : (fun _ : Fin 1 ↦ (0 : ℤ)) - e ≠ fun _ ↦ 0 := fun h0 ↦ by
    simpa [e] using congrFun h0 0
  simp [this, hh, dotProduct]

/-- The matrix field `a(j) = j • 1`. -/
noncomputable def a : (Fin 1 → ℤ) → Matrix (Fin 1) (Fin 1) ℝ := fun j ↦ (j 0 : ℝ) • 1

/-- The Leibniz Check: `D₊(a δ₁)(0) = h⁻¹`. -/
theorem fwdQuot_matMul_δ_one (h : ℝ) :
    fwdQuot h e (matMul a (δ 1)) 0 = fun _ ↦ h⁻¹ := by
  rw [fwdQuot_matMul_apply]
  have h1 : (0 : Fin 1 → ℤ) + e = fun _ ↦ 1 := by ext; simp [e]
  have h0 : (0 : Fin 1 → ℤ) ≠ fun _ ↦ 1 := fun h0 ↦ by simpa using congrFun h0 0
  ext i
  fin_cases i
  simp [h1, h0, a, δ, e]

/-- Evaluating the first Leibniz factor at `0` instead of `0 + e` gives `0`, not `h⁻¹`. -/
theorem a_zero_mulVec_fwdQuot (h : ℝ) : a 0 *ᵥ fwdQuot h e (δ 1) 0 = 0 := by
  ext i
  simp [a]

end TauCeti.SymmetricHyperbolic.LatticeGrid.Examples
