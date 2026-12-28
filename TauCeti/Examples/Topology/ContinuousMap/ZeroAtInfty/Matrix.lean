/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.InputFirst
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Reindex
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Shift

/-!
# Matrices of operators on null families: worked examples

This file computes the output-first matrices `ContinuousLinearMap.matrixCoeff` of a few basic
operators between the model spaces `C₀(I, R)`, and shows how the conventions behave.

* **Reindexing.** For the cyclic permutation `σ = (0 1 2)` of `Fin 3` (Mathlib's `finRotate 3`),
  reindexing `f ↦ f ∘ σ⁻¹` (`ZeroAtInftyContinuousMap.congrLeft` along `σ`) sends `single 0 1` to
  `single 1 1`, so its matrix has the entries `1` at `(1, 0)`, `(2, 1)` and `(0, 2)`. The other
  convention `f ↦ f ∘ σ` gives the transposed matrix, with the entries `1` at `(0, 1)`, `(1, 2)` and
  `(2, 0)`.
* **Shifts.** On `C₀(ℕ, ℚ_p)` the backward shift `(cₙ) ↦ (cₙ₊₁)` has the entries `1` at
  `(i, i + 1)` and `0` elsewhere; its columns are null and its operator norm is `1`, the supremum of
  its entries. The forward shift has its entries `1` at `(i + 1, i)` and is an isometry.
* **Input-first coordinates.** For `v : ℚ_p² → ℚ_p³`, `v(a, b) = (b, a, 0)`, and
  `u : ℚ_p³ → ℚ_p²`, `u(x, y, z) = (x, y)`, the composite `u ∘ v` swaps the two coordinates. Its
  input-first array is the product `B(v) B(u)` of the input-first arrays, the `2 × 2` swap matrix,
  while the product `B(u) B(v)` in the other order is a `3 × 3` matrix with the entries `1` at
  `(0, 1)` and `(1, 0)` only.
-/

public section

open Filter Topology ContinuousLinearMap ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

namespace TauCeti.MatrixCoeffExample

/-! ### Reindexing along a cyclic permutation -/

section Reindex

variable {R : Type*} [SeminormedRing R]

/-- Reindexing along the cyclic permutation `0 ↦ 1 ↦ 2 ↦ 0` sends `single 0 1` to `single 1 1`. -/
example : congrLeft R R (finRotate 3).toHomeomorphOfDiscrete (single 0 (1 : R)) = single 1 1 := by
  simp [Equiv.toHomeomorphOfDiscrete, finRotate_apply]

/-- The matrix of reindexing `f ↦ f ∘ σ⁻¹` along the cyclic permutation `σ = (0 1 2)` has the
entries `1` at `(1, 0)`, `(2, 1)` and `(0, 2)`. -/
example : (congrLeft R R (finRotate 3).toHomeomorphOfDiscrete :
      C₀(Fin 3, R) →L[R] C₀(Fin 3, R)).matrixCoeff = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Equiv.toHomeomorphOfDiscrete, finRotate_apply]

/-- Reindexing along `σ.symm` is `f ↦ f ∘ σ`. -/
example (f : C₀(Fin 3, R)) (i : Fin 3) :
    congrLeft R R (finRotate 3).toHomeomorphOfDiscrete.symm f i = f (finRotate 3 i) := by
  simp [Equiv.toHomeomorphOfDiscrete]

/-- The convention `f ↦ f ∘ σ` gives the transposed matrix, with the entries `1` at `(0, 1)`,
`(1, 2)` and `(2, 0)`. -/
example : (congrLeft R R (finRotate 3).toHomeomorphOfDiscrete.symm :
      C₀(Fin 3, R) →L[R] C₀(Fin 3, R)).matrixCoeff = !![0, 1, 0; 0, 0, 1; 1, 0, 0] := by
  rw [matrixCoeff_congrLeft_symm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Equiv.toHomeomorphOfDiscrete, finRotate_apply]

end Reindex

/-! ### Shifts on `C₀(ℕ, ℚ_p)` -/

section Shift

variable (p : ℕ) [Fact p.Prime]

/-- The backward shift has the entries `1` at `(i, i + 1)` and `0` elsewhere. -/
theorem matrixCoeff_leftShift (i j : ℕ) :
    (leftShift ℚ_[p] ℚ_[p]).matrixCoeff i j = if j = i + 1 then 1 else 0 := by
  simp [matrixCoeff_apply, Pi.single_apply, eq_comm]

/-- The columns of the backward shift are null. -/
example (j : ℕ) :
    Tendsto (fun i ↦ (leftShift ℚ_[p] ℚ_[p]).matrixCoeff i j) cofinite (𝓝 0) :=
  tendsto_matrixCoeff_cofinite _ j

/-- The backward shift has norm `1`, the supremum of the norms of its entries. -/
example : ‖leftShift ℚ_[p] ℚ_[p]‖ = ⨆ q : ℕ × ℕ, ‖(leftShift ℚ_[p] ℚ_[p]).matrixCoeff q.1 q.2‖ ∧
    ‖leftShift ℚ_[p] ℚ_[p]‖ = 1 := by
  have hle (q : ℕ × ℕ) : ‖(leftShift ℚ_[p] ℚ_[p]).matrixCoeff q.1 q.2‖ ≤ 1 := by
    simp only [matrixCoeff_leftShift]
    split_ifs <;> simp
  rw [opNorm_eq_iSup_norm_matrixCoeff]
  refine ⟨rfl, le_antisymm (ciSup_le hle) ?_⟩
  refine le_trans (le_of_eq ?_) (le_ciSup ⟨1, Set.forall_mem_range.2 hle⟩ (0, 1))
  simp [matrixCoeff_leftShift]

/-- The forward shift has the entries `1` at `(i + 1, i)` and `0` elsewhere. -/
example (i j : ℕ) :
    (rightShift ℚ_[p] ℚ_[p]).matrixCoeff i j = if i = j + 1 then 1 else 0 := by
  rw [matrixCoeff_apply, rightShift_single]
  simp [Pi.single_apply]

/-- The forward shift is an isometry. -/
example : Isometry (rightShift ℚ_[p] ℚ_[p]) :=
  isometry_rightShift ℚ_[p]

end Shift

/-! ### Composition in input-first coordinates -/

section InputFirst

variable (p : ℕ) [Fact p.Prime]

/-- The map `u : ℚ_p³ → ℚ_p²`, `u(x, y, z) = (x, y)`, given by its output-first matrix. -/
noncomputable def projCLM : C₀(Fin 3, ℚ_[p]) →L[ℚ_[p]] C₀(Fin 2, ℚ_[p]) :=
  Matrix.toZeroAtInftyCLM !![1, 0, 0; 0, 1, 0] (fun _ ↦ by simp [Filter.cofinite_eq_bot])
    ⟨1, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩

/-- The map `v : ℚ_p² → ℚ_p³`, `v(a, b) = (b, a, 0)`, given by its output-first matrix. -/
noncomputable def swapCLM : C₀(Fin 2, ℚ_[p]) →L[ℚ_[p]] C₀(Fin 3, ℚ_[p]) :=
  Matrix.toZeroAtInftyCLM !![0, 1; 1, 0; 0, 0] (fun _ ↦ by simp [Filter.cofinite_eq_bot])
    ⟨1, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩

/-- The input-first array of `u ∘ v` is the product `B(v) B(u)`, the `2 × 2` swap matrix, while the
product `B(u) B(v)` in the other order is `3 × 3`, with the entries `1` at `(0, 1)` and `(1, 0)`
only. -/
example : ((projCLM p).comp (swapCLM p)).matrixCoeffInputFirst =
      (swapCLM p).matrixCoeffInputFirst * (projCLM p).matrixCoeffInputFirst ∧
    ((projCLM p).comp (swapCLM p)).matrixCoeffInputFirst = !![0, 1; 1, 0] ∧
    (projCLM p).matrixCoeffInputFirst * (swapCLM p).matrixCoeffInputFirst =
      !![0, 1, 0; 1, 0, 0; 0, 0, 0] := by
  have hu : (projCLM p).matrixCoeffInputFirst = !![1, 0; 0, 1; 0, 0] := by
    rw [matrixCoeffInputFirst_eq_transpose, projCLM, matrixCoeff_toZeroAtInftyCLM]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hv : (swapCLM p).matrixCoeffInputFirst = !![0, 1, 0; 1, 0, 0] := by
    rw [matrixCoeffInputFirst_eq_transpose, swapCLM, matrixCoeff_toZeroAtInftyCLM]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨matrixCoeffInputFirst_comp _ _, ?_, ?_⟩
  · rw [matrixCoeffInputFirst_comp, hu, hv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [hu, hv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

end InputFirst

end TauCeti.MatrixCoeffExample
