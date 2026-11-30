/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.LinearAlgebra.BilinearForm.CausalCharacter
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Signatures and causal characters: checks

These examples check the signature algebra and the causal characters of real bilinear forms:

* orthogonal sums of signatures `(2, 1)` and `(1, 2)` have signature `(3, 3)`, and multiplication
  by `−1` exchanges the two indices of inertia;
* for `diag(−1, −1, 1)` on `ℝ³`, `e₀` is timelike, `e₀ + e₂` is null, `e₂` and `0` are
  spacelike, and `0` is not causal;
* the form `x₁y₂ + x₂y₁` on `ℝ²` takes the values `−1` and `1` on the orthogonal vectors
  `(e₁ − e₂)/√2` and `(e₁ + e₂)/√2`, and has signature `(1, 1)`, although the diagonal of its
  standard Gram matrix vanishes.
-/

public noncomputable section

open LinearMap.BilinForm

namespace TauCeti.Examples.CausalCharacter

/-- Orthogonal sums of signatures `(2, 1)` and `(1, 2)` have signature `(3, 3)`. -/
example {M M' : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] [AddCommGroup M']
    [Module ℝ M'] [FiniteDimensional ℝ M'] (Q : QuadraticForm ℝ M) (Q' : QuadraticForm ℝ M')
    (hQ : sigPos Q = 2 ∧ sigNeg Q = 1) (hQ' : sigPos Q' = 1 ∧ sigNeg Q' = 2) :
    sigPos (Q.prod Q') = 3 ∧ sigNeg (Q.prod Q') = 3 := by
  simp [hQ.1, hQ.2, hQ'.1, hQ'.2]

/-- Multiplication by `−1` exchanges the two indices of inertia. -/
example {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M) :
    sigPos ((-1 : ℝ) • Q) = sigNeg Q ∧ sigNeg ((-1 : ℝ) • Q) = sigPos Q := by
  simp

/-- The form `diag(−1, −1, 1)` on `ℝ³`. -/
abbrev diagForm : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal ![-1, -1, 1])

private theorem diagForm_apply (v : Fin 3 → ℝ) :
    diagForm v v = -(v 0 * v 0) - v 1 * v 1 + v 2 * v 2 := by
  simp [Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_three, Matrix.mulVec_diagonal]
  ring

/-- In `diag(−1, −1, 1)`, `e₀` is timelike, `e₀ + e₂` is null, `e₂` and `0` are spacelike, and
`0` is not causal. -/
example :
    diagForm.IsTimelike (Pi.single 0 1) ∧ diagForm.IsNull (Pi.single 0 1 + Pi.single 2 1) ∧
      diagForm.IsSpacelike (Pi.single 2 1) ∧ diagForm.IsSpacelike 0 ∧ ¬diagForm.IsCausal 0 := by
  refine ⟨?_, isNull_iff.mpr ⟨?_, fun h ↦ ?_⟩, isSpacelike_iff.mpr (Or.inl ?_),
    isSpacelike_zero _, not_isCausal_zero _⟩
  · rw [isTimelike_iff, diagForm_apply]
    norm_num
  · rw [diagForm_apply]
    norm_num
  · simpa using congrFun h 0
  · rw [diagForm_apply]
    norm_num

/-- The form `x₁y₂ + x₂y₁` on `ℝ²`. -/
abbrev hypForm : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  Matrix.toBilin' !![0, 1; 1, 0]

private theorem hypForm_apply (v w : Fin 2 → ℝ) : hypForm v w = v 0 * w 1 + v 1 * w 0 := by
  simp [Matrix.toBilin'_apply', dotProduct, Fin.sum_univ_two, Matrix.mulVec]

/-- The Gram matrix of `x₁y₂ + x₂y₁` has zero diagonal; the form takes the values `−1` and `1` on
the orthogonal vectors `(e₁ − e₂)/√2` and `(e₁ + e₂)/√2`, and has signature `(1, 1)`. -/
example :
    hypForm (Pi.single 0 1) (Pi.single 0 1) = 0 ∧ hypForm (Pi.single 1 1) (Pi.single 1 1) = 0 ∧
      hypForm ((√2)⁻¹ • ![1, -1]) ((√2)⁻¹ • ![1, -1]) = -1 ∧
      hypForm ((√2)⁻¹ • ![1, 1]) ((√2)⁻¹ • ![1, 1]) = 1 ∧
      hypForm ((√2)⁻¹ • ![1, -1]) ((√2)⁻¹ • ![1, 1]) = 0 ∧
      sigPos hypForm.toQuadraticMap = 1 ∧ sigNeg hypForm.toQuadraticMap = 1 := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  have hneg : 0 < sigNeg hypForm.toQuadraticMap :=
    (exists_isTimelike_iff hypForm).mp ⟨![1, -1], by rw [isTimelike_iff, hypForm_apply]; norm_num⟩
  have hpos : 0 < sigPos hypForm.toQuadraticMap := (exists_isSpacelike_ne_zero_iff hypForm).mp
    ⟨![1, 1], isSpacelike_iff.mpr (Or.inl (by rw [hypForm_apply]; norm_num)),
      fun h ↦ by simpa using congrFun h 0⟩
  have hsum := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := hypForm.toQuadraticMap)
  rw [Module.finrank_fin_fun] at hsum
  refine ⟨by simp, by simp, ?_, ?_, ?_, by omega, by omega⟩ <;>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, h2, hypForm_apply] <;>
    norm_num

end TauCeti.Examples.CausalCharacter

end
