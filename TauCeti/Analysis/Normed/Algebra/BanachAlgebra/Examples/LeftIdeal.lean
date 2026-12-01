/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basis

/-!
# A left ideal of complex matrices that is not a right ideal

The submodule `firstColumnZero` of two-by-two complex matrices is the intersection of the
kernels of the entry maps for column zero. The lemma `firstColumnZero_mul` shows stability
under left multiplication, while `firstColumnZero_not_right_ideal` uses `Matrix.single` to
witness failure of stability under right multiplication.
-/

public section

namespace TauCeti.BanachAlgebras

/-- The submodule `firstColumnZero` consists of two-by-two complex matrices vanishing in
column `0`. -/
def firstColumnZero : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  ⨅ i : Fin 2, LinearMap.ker (Matrix.entryLinearMap ℂ ℂ i 0)

/-- The underlying set of `firstColumnZero` is specified by the entries of column `0`. -/
@[simp] theorem firstColumnZero_coe :
    (firstColumnZero : Set (Matrix (Fin 2) (Fin 2) ℂ)) = {A | ∀ i, A i 0 = 0} := by
  rw [firstColumnZero]
  ext A
  simp only [SetLike.mem_coe, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.entryLinearMap_apply,
    Set.mem_ofPred_eq]

/-- Membership in `firstColumnZero` is equivalent to vanishing of every entry in column `0`. -/
@[simp] theorem mem_firstColumnZero_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    A ∈ firstColumnZero ↔ ∀ i, A i 0 = 0 := by
  exact Set.ext_iff.mp firstColumnZero_coe A

/-- The submodule `firstColumnZero` absorbs multiplication by arbitrary matrices on the left. -/
theorem firstColumnZero_mul {B : Matrix (Fin 2) (Fin 2) ℂ} (hB : B ∈ firstColumnZero)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : A * B ∈ firstColumnZero := by
  rw [mem_firstColumnZero_iff] at hB ⊢
  intro i
  simp only [Matrix.mul_apply, hB, mul_zero, Finset.sum_const_zero]

/-- The matrix units `E₀₁` and `E₁₀` witness failure of right-multiplication closure:
`E₀₁` belongs to `firstColumnZero`, but its right product with `E₁₀` does not. -/
theorem firstColumnZero_not_right_ideal :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A ∈ firstColumnZero ∧ A * B ∉ firstColumnZero := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, ?_, ?_⟩ <;>
    simp only [mem_firstColumnZero_iff]
  · have hne : (1 : Fin 2) ≠ 0 := by decide
    exact fun i ↦ Matrix.single_apply_of_col_ne 0 i hne 1
  · have hmul :
        Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ) * Matrix.single 1 0 1 =
          Matrix.single 0 0 1 := by
      simp only [Matrix.single_mul_single_same, mul_one]
    rw [hmul]
    intro h
    have h00 : (1 : ℂ) = 0 := by
      simpa only [Matrix.single_apply_same] using h 0
    exact one_ne_zero h00

end TauCeti.BanachAlgebras
