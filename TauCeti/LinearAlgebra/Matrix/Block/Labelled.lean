/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inverses of matrices respecting labellings of their rows and columns

Label the rows of a square matrix `P` by `f : ι → X` and its columns by `g : ι → X`, and suppose
that `P` only connects rows and columns of the same label: `P i j = 0` whenever `f i ≠ g j`. For
an index type `X` of degrees, this says that `P` is homogeneous of degree zero from the grading
`g` to the grading `f`, as for the change of basis between two homogeneous bases of a graded
module. If `P` is invertible, its inverse connects rows and columns of the same label the other
way round: `P⁻¹ i j = 0` whenever `g i ≠ f j`
(`Matrix.units_inv_apply_eq_zero_of_apply_eq_zero`).

The proof compares the diagonal indicator matrices `E_f` and `E_g` of a single label: the
hypothesis says `E_f P = P E_g`, so `P⁻¹ E_f = E_g P⁻¹`, whose entries give the conclusion. No
commutativity of the entries is needed, and the labels need not be ordered, unlike for
block triangular matrices (`Matrix.BlockTriangular`). The rows and the columns carry different
labellings, which is what a change of basis between two bases of a graded module needs; for a
single subset of the indices labelling rows and columns alike, the corresponding statement about
Mathlib's nonsingular inverse is `Matrix.inv_apply_eq_zero_of_notMem_of_mem`.
-/

public section

namespace Matrix

variable {ι R X : Type*} [Fintype ι] [DecidableEq ι] [Semiring R]

/-- **An invertible matrix respecting labellings has an inverse respecting them.** If `P` has
vanishing `(i, j)` entry whenever the label `f i` of the row differs from the label `g j` of the
column, then `P⁻¹` has vanishing `(i, j)` entry whenever `g i ≠ f j`. -/
theorem units_inv_apply_eq_zero_of_apply_eq_zero {P : (Matrix ι ι R)ˣ} {f g : ι → X}
    (hP : ∀ i j, f i ≠ g j → (P : Matrix ι ι R) i j = 0) {i j : ι} (hij : g i ≠ f j) :
    (↑P⁻¹ : Matrix ι ι R) i j = 0 := by
  classical
  -- The diagonal indicator matrices of the label `f j` for the two labellings.
  set Ef : Matrix ι ι R := diagonal fun k ↦ if f k = f j then 1 else 0
  set Eg : Matrix ι ι R := diagonal fun k ↦ if g k = f j then 1 else 0
  have hfg : Ef * (P : Matrix ι ι R) = P * Eg := by
    ext a b
    rw [diagonal_mul, mul_diagonal]
    by_cases hab : f a = g b
    · rw [hab]
      split_ifs <;> simp
    · rw [hP a b hab, mul_zero, zero_mul]
  have hinv : (↑P⁻¹ : Matrix ι ι R) * Ef = Eg * (↑P⁻¹ : Matrix ι ι R) := by
    calc (↑P⁻¹ : Matrix ι ι R) * Ef = ↑P⁻¹ * (Ef * (P : Matrix ι ι R)) * ↑P⁻¹ := by
          rw [mul_assoc, mul_assoc, Units.mul_inv, mul_one]
      _ = ↑P⁻¹ * ((P : Matrix ι ι R) * Eg) * ↑P⁻¹ := by rw [hfg]
      _ = Eg * (↑P⁻¹ : Matrix ι ι R) := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have h := congr_fun₂ hinv i j
  rwa [mul_diagonal, diagonal_mul, ite_eq_left rfl, ite_eq_right hij, mul_one, zero_mul] at h

end Matrix
