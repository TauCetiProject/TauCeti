/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace

/-!
# Shifted and scaled entry arrays

Scaling by the reciprocal square root of the dimension and adding a deterministic
matrix gives the inputs to Hermitian dilation in the circular-law argument. The Hermitian
dilation of such an array, and at a nonreal spectral parameter its normalized resolvent trace,
are continuous in the entries.
-/

public section

namespace Matrix

/-- Scale a square array of entries by the reciprocal square root of its dimension and add
the deterministic matrix `D`. -/
noncomputable def addInvSqrtCardSmulEntries {n : Type*} [Fintype n]
    (D : Matrix n n ℂ) (x : n × n → ℂ) : Matrix n n ℂ :=
  D + (Real.sqrt (Fintype.card n))⁻¹ • Matrix.of (fun i j ↦ x (i, j))

theorem addInvSqrtCardSmulEntries_def {n : Type*} [Fintype n]
    (D : Matrix n n ℂ) (x : n × n → ℂ) :
    D.addInvSqrtCardSmulEntries x =
      D + (Real.sqrt (Fintype.card n))⁻¹ • Matrix.of (fun i j ↦ x (i, j)) := (rfl)

/-- Each shifted entry is the corresponding deterministic entry plus the rescaled input. -/
@[simp]
theorem addInvSqrtCardSmulEntries_apply {n : Type*} [Fintype n]
    (D : Matrix n n ℂ) (x : n × n → ℂ) (i j : n) :
    D.addInvSqrtCardSmulEntries x i j = D i j + (Real.sqrt (Fintype.card n))⁻¹ • x (i, j) := by
  rw [addInvSqrtCardSmulEntries_def, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply]

/-- Shifting and rescaling an entry array acts separately on each row. -/
theorem row_addInvSqrtCardSmulEntries {n : Type*} [Fintype n]
    (D : Matrix n n ℂ) (x : n × n → ℂ) (i : n) :
    (D.addInvSqrtCardSmulEntries x).row i =
      fun j ↦ D.row i j + (Real.sqrt (Fintype.card n))⁻¹ • x (i, j) := by
  funext j
  simp only [Matrix.row_apply, addInvSqrtCardSmulEntries_apply]

/-- Shifting the entry array of a matrix `M` by the scalar matrix `-z` gives `M / √(card n) - z`,
with the real scaling written as a complex scalar. -/
theorem addInvSqrtCardSmulEntries_neg_smul_one {n : Type*} [Fintype n] [DecidableEq n] (z : ℂ)
    (M : Matrix n n ℂ) :
    (-(z • 1) : Matrix n n ℂ).addInvSqrtCardSmulEntries (fun ij ↦ M ij.1 ij.2) =
      Complex.ofReal ((Real.sqrt (Fintype.card n))⁻¹) • M - z • 1 := by
  ext i j
  simp [Complex.real_smul, sub_eq_neg_add]

/-- Scaling an array by a fixed factor and adding a fixed shift is continuous in the entries. -/
theorem continuous_addInvSqrtCardSmulEntries {n : Type*} [Fintype n]
    (D : Matrix n n ℂ) : Continuous D.addInvSqrtCardSmulEntries := by
  unfold addInvSqrtCardSmulEntries
  fun_prop

/-- The Hermitian dilation `[[0, Z], [Zᴴ, 0]]` of the shifted and rescaled array
`Z = D.addInvSqrtCardSmulEntries x` is continuous in the entries `x`. -/
theorem continuous_fromBlocks_addInvSqrtCardSmulEntries {n : Type*} [Fintype n]
    (D : Matrix n n ℂ) :
    Continuous fun x ↦ fromBlocks 0 (D.addInvSqrtCardSmulEntries x)
      (D.addInvSqrtCardSmulEntries x)ᴴ 0 := by
  have hZ := continuous_addInvSqrtCardSmulEntries D
  exact continuous_const.matrix_fromBlocks hZ hZ.matrix_conjTranspose continuous_const

/-- At a nonreal spectral parameter, the normalized resolvent trace of the Hermitian dilation
`[[0, Z], [Zᴴ, 0]]` of the shifted and rescaled array `Z = D.addInvSqrtCardSmulEntries x` is
continuous in the entries `x`. -/
theorem continuous_normalizedResolventTrace_fromBlocks_addInvSqrtCardSmulEntries {n : Type*}
    [Fintype n] [DecidableEq n] (D : Matrix n n ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    Continuous fun x ↦ (fromBlocks 0 (D.addInvSqrtCardSmulEntries x)
      (D.addInvSqrtCardSmulEntries x)ᴴ 0).normalizedResolventTrace z :=
  (continuous_fromBlocks_addInvSqrtCardSmulEntries D).matrix_normalizedResolventTrace_of_isHermitian
    (fun _ ↦ IsHermitian.fromBlocks isHermitian_zero rfl isHermitian_zero) hz

end Matrix
