/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Corner
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary.Permutation
import TauCeti.Data.Fin.Basic

/-!
# Corner matrices under conjugation

For a ring `A` and `n : ℕ`, the left corner matrix `L(a, y) = [[a, y], [0, 1]]` and the right
corner matrix `R(b, p) = [[1, p], [0, b]]` in `GL (n + 1) A` are the matrices whose last row,
respectively first column, is the standard one. This file records how they behave under the
conjugations used to compare standard forms (Bass–Milnor–Serre, §9):

* an elementary matrix of size `n + 1` whose two indices avoid the last index is the left corner
  matrix `L(e, 0)` of an elementary matrix `e` of size `n`, and one whose two indices avoid `0`
  is a right corner matrix `R(e, 0)`; an elementary matrix `e_{i,n}(t)` of the last column is
  `L(1, y)`, and one `e_{0,j}(t)` of the first row is `R(1, p)`;
* for the elementary signed cyclic permutation matrix `σ = TauCeti.signedCycleGL n`, the
  conjugation `x ↦ σ⁻¹ x σ` carries `L(a, 0)` to `R(a, 0)` and the lower left elementary matrix
  `e_{n,0}(t)` to `e_{0,1}(-t)`;
* conjugation by `L(g, 0)`, `R(g, 0)`, `L(1, z)` or `R(1, q)` carries corner matrices of the
  same side to corner matrices, with explicit data.

## References

* H. Bass, J. Milnor, J.-P. Serre, *Solution of the congruence subgroup problem for `SLₙ`
  (`n ≥ 3`) and `Sp₂ₙ` (`n ≥ 2`)*, Publ. Math. IHÉS **33** (1967), §9.
-/

public section

open Matrix

namespace TauCeti

variable {A : Type*} [Ring A] {n : ℕ}

/-! ### Elementary matrices as corner matrices -/

/-- An elementary matrix at two of the first `n` indices is the left corner matrix of the
elementary matrix of size `n` at those indices. -/
theorem transvectionUnit_castSucc_eq_leftCornerGL {i j : Fin n} (hij : i ≠ j) (t : A) :
    transvectionUnit (Fin.castSucc_injective n |>.ne hij) t =
      leftCornerGL (transvectionUnit hij t) 0 := by
  ext k l
  induction k using Fin.lastCases <;> induction l using Fin.lastCases <;>
    simp [coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Matrix.single_apply,
      Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

/-- An elementary matrix at two of the last `n` indices is the right corner matrix of the
elementary matrix of size `n` at those indices. -/
theorem transvectionUnit_succ_eq_rightCornerGL {i j : Fin n} (hij : i ≠ j) (t : A) :
    transvectionUnit (Fin.succ_injective n |>.ne hij) t =
      rightCornerGL (transvectionUnit hij t) 0 := by
  ext k l
  induction k using Fin.cases <;> induction l using Fin.cases <;>
    simp [coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Matrix.single_apply,
      Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- An elementary matrix in the last column is a left corner matrix with identity block. -/
theorem transvectionUnit_castSucc_last_eq_leftCornerGL (i : Fin n) (t : A) :
    transvectionUnit (Fin.castSucc_ne_last i) t = leftCornerGL 1 (Pi.single i t) := by
  ext k l
  induction k using Fin.lastCases <;> induction l using Fin.lastCases <;>
    simp [coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Matrix.single_apply,
      Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm, Pi.single_apply, eq_comm]

/-- An elementary matrix in the first row is a right corner matrix with identity block. -/
theorem transvectionUnit_zero_succ_eq_rightCornerGL (j : Fin n) (t : A) :
    transvectionUnit (Fin.succ_ne_zero j).symm t = rightCornerGL 1 (Pi.single j t) := by
  ext k l
  induction k using Fin.cases <;> induction l using Fin.cases <;>
    simp [coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Matrix.single_apply,
      Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Pi.single_apply, eq_comm]

/-! ### Conjugation by the signed cyclic permutation matrix -/

/-- The conjugation `x ↦ σ⁻¹ x σ` by the signed cyclic permutation matrix `σ` moves the
stabilization `a ⊕ 1` to `1 ⊕ a`. -/
theorem signedCycleGL_inv_mul_leftCornerGL_mul_signedCycleGL (a : GL (Fin n) A) :
    (signedCycleGL n)⁻¹ * leftCornerGL a 0 * signedCycleGL n = rightCornerGL a 0 := by
  ext k l
  rw [coe_signedCycleGL_inv_mul_mul_signedCycleGL_apply]
  induction k using Fin.cases <;> induction l using Fin.cases <;>
    simp [Fin.succ_ne_zero, Fin.neg_one_eq_last, Fin.succ_sub_one_eq_castSucc]

/-- The conjugation `x ↦ σ⁻¹ x σ` by the signed cyclic permutation matrix `σ` moves the lower left
elementary matrix `e_{n,0}(t)` to `e_{0,1}(-t)`. -/
theorem signedCycleGL_inv_mul_transvectionUnit_mul_signedCycleGL [NeZero n] (t : A) :
    (signedCycleGL n)⁻¹ * transvectionUnit Fin.last_pos'.ne' t * signedCycleGL n =
      transvectionUnit (Fin.succ_ne_zero (0 : Fin n)).symm (-t) := by
  have h₀ (i : Fin n) : (0 : Fin (n + 1)) = i.castSucc ↔ i = 0 := by
    rw [eq_comm, Fin.castSucc_eq_zero_iff]
  have h₁ (i : Fin n) : (1 : Fin (n + 1)) = i.succ ↔ i = 0 := by
    rw [← Fin.succ_zero_eq_one', Fin.succ_inj, eq_comm]
  ext k l
  rw [coe_signedCycleGL_inv_mul_mul_signedCycleGL_apply]
  induction k using Fin.cases <;> induction l using Fin.cases <;>
    simp [coe_transvectionUnit_eq_one_add_single, Matrix.one_apply, Matrix.single_apply,
      Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, Fin.neg_one_eq_last,
      Fin.succ_sub_one_eq_castSucc, (Fin.castSucc_ne_last _).symm, NeZero.ne n, h₀, h₁] <;>
    split_ifs <;> simp

/-! ### Conjugating corner matrices -/

/-- Conjugating a left corner matrix by the stabilization `g ⊕ 1` conjugates its block by `g`. -/
theorem leftCornerGL_mul_leftCornerGL_mul_inv (g a : GL (Fin n) A) (y : Fin n → A) :
    leftCornerGL g 0 * leftCornerGL a y * (leftCornerGL g 0)⁻¹ =
      leftCornerGL (g * a * g⁻¹) ((g : Matrix (Fin n) (Fin n) A) *ᵥ y) := by
  simp [leftCornerGL_inv, leftCornerGL_mul_leftCornerGL]

/-- Conjugating a right corner matrix by the stabilization `1 ⊕ g` conjugates its block by `g`. -/
theorem rightCornerGL_mul_rightCornerGL_mul_inv (g b : GL (Fin n) A) (p : Fin n → A) :
    rightCornerGL g 0 * rightCornerGL b p * (rightCornerGL g 0)⁻¹ =
      rightCornerGL (g * b * g⁻¹) (p ᵥ* ((g⁻¹ : GL (Fin n) A) : Matrix (Fin n) (Fin n) A)) := by
  simp [rightCornerGL_inv, rightCornerGL_mul_rightCornerGL]

/-- Conjugating a left corner matrix `L(a, y)` by `L(1, z)` replaces `y` by `y + z - a z`. -/
theorem leftCornerGL_one_mul_leftCornerGL_mul_inv (z : Fin n → A) (a : GL (Fin n) A)
    (y : Fin n → A) :
    leftCornerGL 1 z * leftCornerGL a y * (leftCornerGL 1 z)⁻¹ =
      leftCornerGL a (y + z - (a : Matrix (Fin n) (Fin n) A) *ᵥ z) := by
  simp [leftCornerGL_inv, leftCornerGL_mul_leftCornerGL, Matrix.mulVec_neg, neg_add_eq_sub]

/-- Conjugating a right corner matrix `R(b, p)` by `R(1, q)` replaces `p` by `p + q b - q`. -/
theorem rightCornerGL_one_mul_rightCornerGL_mul_inv (q : Fin n → A) (b : GL (Fin n) A)
    (p : Fin n → A) :
    rightCornerGL 1 q * rightCornerGL b p * (rightCornerGL 1 q)⁻¹ =
      rightCornerGL b (p + q ᵥ* (b : Matrix (Fin n) (Fin n) A) - q) := by
  simp [rightCornerGL_inv, rightCornerGL_mul_rightCornerGL, neg_add_eq_sub]

end TauCeti
