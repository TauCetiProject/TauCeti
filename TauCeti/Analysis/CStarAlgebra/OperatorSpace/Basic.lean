/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.ScalarMulMul
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Algebra.Order.GroupWithZero.Basic
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular

/-!
# Abstract operator spaces

An **abstract operator space** is a complex normed space `E` with a norm on every space
`M_{m,n}(E)` of rectangular matrices, equal to the norm of `E` on `M_{1,1}(E) = E` and satisfying
Ruan's axioms

* `‖x ⊕ y‖ = max ‖x‖ ‖y‖` for the block-diagonal sum of two matrices, and
* `‖α x β‖ ≤ ‖α‖ ‖x‖ ‖β‖` for scalar matrices `α` and `β` with their operator norms.

The levels `m = 0` and `n = 0` are included; there the matrix space and the norm are zero.

## Main declarations

* `TauCeti.OperatorSpace`: operator space structures on a complex normed space.
* `TauCeti.OperatorSpace.matrixNorm`: the norm of a matrix `x : Matrix m n E` over any finite
  index types, with `matrixNorm_fromBlocks_zero₁₂_zero₂₁` and `matrixNorm_scalarMulMul_le` (Ruan's
  axioms), `matrixNorm_of_unique` (level one is `E`) and `matrixNorm_of_isEmpty_left`,
  `matrixNorm_of_isEmpty_right` (level zero).
* `TauCeti.OperatorSpace.matrixNorm_add_le`, `matrixNorm_smul`, `matrixNorm_eq_zero_iff`:
  `matrixNorm` is a norm.
* `TauCeti.OperatorSpace.matrixNorm_reindex`, `matrixNorm_submatrix_le`: invariance under
  reindexing, and monotonicity under passing to a submatrix.
* `TauCeti.OperatorSpace.norm_entry_le_matrixNorm`,
  `TauCeti.OperatorSpace.matrixNorm_le_sum_norm_entry`: the matrix norm lies between the largest
  norm of an entry and the sum of the norms of the entries.
* `TauCeti.OperatorSpace.norm_sum_smul_le_matrixNorm`: a matrix acts on pairs of scalar vectors with
  norm at most its matrix norm.
* `TauCeti.OperatorSpace.matrixNorm_diagonal`: the norm of a diagonal matrix.
* `TauCeti.OperatorSpace.Core`: Ruan matrix norms on a complex vector space without a given norm,
  with the normed space and the operator space that they define (`Core.norm_def`,
  `Core.matrixNorm_toOperatorSpace`).

## Implementation notes

The class stores the norms only for the index types `Fin m` and `Fin n`, to stay in a fixed
universe, and `matrixNorm` transports them to all finite index types; by Ruan's second axiom the
result does not depend on the enumerations.

The class does not ask for the triangle inequality or for homogeneity, since they follow from
Ruan's axioms. For positive `a > ‖x‖` and `b > ‖y‖`, the sum `x + y` is the block-diagonal matrix
`a⁻¹ x ⊕ b⁻¹ y`, of norm at most `1`, multiplied by the row `[√a, √b]` and the column `[√a, √b]`,
each of norm at most `√(a + b)`.

## References

* Z.-J. Ruan, *Subspaces of C*-algebras*, J. Funct. Anal. 76 (1988), 217–230: the abstract
  characterization of operator spaces by the two axioms.
* E. G. Effros and Z.-J. Ruan, *Operator Spaces*, London Math. Soc. Monographs 23, Oxford
  University Press, 2000, Chapter 2.
* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003, §2.2.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2002,
  Chapter 13.
-/

public section

open Matrix CStarMatrix
open scoped ComplexOrder

namespace TauCeti

/-- An **abstract operator space** structure on a complex normed space `E`: a norm on every space
`M_{m,n}(E)` of rectangular matrices which is the norm of `E` at level one and satisfies Ruan's
axioms `‖x ⊕ y‖ = max ‖x‖ ‖y‖` and `‖α x β‖ ≤ ‖α‖ ‖x‖ ‖β‖`. -/
@[ext]
class OperatorSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- The norm on `M_{m,n}(E)` for the index types `Fin m` and `Fin n`. Use
  `OperatorSpace.matrixNorm`, which allows all finite index types. -/
  finMatrixNorm (m n : ℕ) : Matrix (Fin m) (Fin n) E → ℝ
  /-- Matrix norms are nonnegative. This has content only when `m = 0` or `n = 0`. -/
  finMatrixNorm_nonneg {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) : 0 ≤ finMatrixNorm m n x
  /-- Level one is the normed space `E`. -/
  finMatrixNorm_one_one (x : Matrix (Fin 1) (Fin 1) E) : finMatrixNorm 1 1 x = ‖x 0 0‖
  /-- Ruan's first axiom, `‖x ⊕ y‖ = max ‖x‖ ‖y‖`. -/
  finMatrixNorm_fromBlocks_zero₁₂_zero₂₁ {m n p q : ℕ} (x : Matrix (Fin m) (Fin n) E)
    (y : Matrix (Fin p) (Fin q) E) :
    finMatrixNorm (m + p) (n + q)
      ((fromBlocks x 0 0 y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) =
      max (finMatrixNorm m n x) (finMatrixNorm p q y)
  /-- Ruan's second axiom, `‖α x β‖ ≤ ‖α‖ ‖x‖ ‖β‖`. -/
  finMatrixNorm_scalarMulMul_le {m n p q : ℕ} (α : Matrix (Fin p) (Fin m) ℂ)
    (x : Matrix (Fin m) (Fin n) E) (β : Matrix (Fin n) (Fin q) ℂ) :
    finMatrixNorm p q (scalarMulMul α x β) ≤ ‖ofMatrix α‖ * finMatrixNorm m n x * ‖ofMatrix β‖

namespace OperatorSpace

/-! ### Consequences of Ruan's axioms on a vector space -/

section Triangle

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The scalar row `[s, t]`, with entries understood as multiples of the identity matrix. -/
private def scalarRow (m : ℕ) (s t : ℂ) : Matrix (Fin m) (Fin m ⊕ Fin m) ℂ :=
  fromCols (s • (1 : Matrix (Fin m) (Fin m) ℂ)) (t • (1 : Matrix (Fin m) (Fin m) ℂ))

/-- The scalar column `[s, t]`, with entries understood as multiples of the identity matrix. -/
private def scalarCol (m : ℕ) (s t : ℂ) : Matrix (Fin m ⊕ Fin m) (Fin m) ℂ :=
  fromRows (s • (1 : Matrix (Fin m) (Fin m) ℂ)) (t • (1 : Matrix (Fin m) (Fin m) ℂ))

/-- The row `[s, t]` of scalar multiples of the identity matrix has norm at most
`√(‖s‖² + ‖t‖²)`. -/
private theorem norm_scalarRow_sq_le {m : ℕ} (s t : ℂ) :
    ‖ofMatrix (scalarRow m s t)‖ ^ 2 ≤
      ‖s‖ ^ 2 + ‖t‖ ^ 2 := by
  refine norm_ofMatrix_sq_le_of_orthogonal_rows (by positivity) (fun i j hij ↦ ?_) fun i ↦ ?_
  · simp [scalarRow, Matrix.one_apply, Fintype.sum_sum_type, hij.symm]
  · simp [scalarRow, Matrix.one_apply, Fintype.sum_sum_type, apply_ite norm, ite_pow]

/-- The column `[s, t]` of scalar multiples of the identity matrix has norm at most
`√(‖s‖² + ‖t‖²)`. -/
private theorem norm_scalarCol_sq_le {m : ℕ} (s t : ℂ) :
    ‖ofMatrix (scalarCol m s t)‖ ^ 2 ≤
      ‖s‖ ^ 2 + ‖t‖ ^ 2 := by
  have h : (ofMatrix (scalarCol m s t)).conjTranspose =
      ofMatrix (scalarRow m (star s) (star t)) := by
    ext i (j | j) <;> simp [scalarRow, scalarCol, Matrix.one_apply, eq_comm]
  rw [← CStarMatrix.norm_conjTranspose, h]
  simpa using norm_scalarRow_sq_le (m := m) (star s) (star t)

/-- The sum of two matrices is the block-diagonal matrix `s⁻² x ⊕ t⁻² y` multiplied by the scalar
row `[s, t]` on the left and by the scalar column `[s, t]` on the right. -/
private theorem add_eq_scalarMulMul {m n : ℕ} {s t : ℂ} (hs : s ≠ 0) (ht : t ≠ 0)
    (x y : Matrix (Fin m) (Fin n) E) :
    x + y = scalarMulMul (scalarRow m s t)
      (fromBlocks ((s * s)⁻¹ • x) 0 0 ((t * t)⁻¹ • y))
      (scalarCol n s t) := by
  ext i j
  have hs' : s * s * (s⁻¹ * s⁻¹) = 1 := by field_simp
  have ht' : t * t * (t⁻¹ * t⁻¹) = 1 := by field_simp
  simp [scalarRow, scalarCol, Matrix.one_apply, smul_smul, mul_ite, ite_smul,
    Fintype.sum_sum_type, hs', ht']

variable {N : ∀ m n : ℕ, Matrix (Fin m) (Fin n) E → ℝ}

private theorem smul_le_of_ruan
    (hmul : ∀ {m n p q : ℕ} (α : Matrix (Fin p) (Fin m) ℂ) (x : Matrix (Fin m) (Fin n) E)
      (β : Matrix (Fin n) (Fin q) ℂ),
      N p q (scalarMulMul α x β) ≤ ‖ofMatrix α‖ * N m n x * ‖ofMatrix β‖)
    (hnonneg : ∀ {m n : ℕ} (x : Matrix (Fin m) (Fin n) E), 0 ≤ N m n x) {m n : ℕ} (c : ℂ)
    (x : Matrix (Fin m) (Fin n) E) : N m n (c • x) ≤ ‖c‖ * N m n x := by
  have h := hmul (c • (1 : Matrix (Fin m) (Fin m) ℂ)) x (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [scalarMulMul_smul_left, scalarMulMul_one_one] at h
  have h1 (k : ℕ) : ‖ofMatrix (1 : Matrix (Fin k) (Fin k) ℂ)‖ ≤ 1 :=
    CStarRing.norm_one_le (E := CStarMatrix (Fin k) (Fin k) ℂ)
  have hc : ‖ofMatrix (c • (1 : Matrix (Fin m) (Fin m) ℂ))‖ ≤ ‖c‖ := by
    rw [← CStarMatrix.smul_of, norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (h1 m)
  exact h.trans <| (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (hnonneg x)) (h1 n)).trans
    (mul_le_mul_of_nonneg_right hc (hnonneg x))

private theorem add_le_of_ruan
    (hmul : ∀ {m n p q : ℕ} (α : Matrix (Fin p) (Fin m) ℂ) (x : Matrix (Fin m) (Fin n) E)
      (β : Matrix (Fin n) (Fin q) ℂ),
      N p q (scalarMulMul α x β) ≤ ‖ofMatrix α‖ * N m n x * ‖ofMatrix β‖)
    (hblock : ∀ {m n p q : ℕ} (x : Matrix (Fin m) (Fin n) E) (y : Matrix (Fin p) (Fin q) E),
      N (m + p) (n + q)
        ((fromBlocks x 0 0 y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) =
        max (N m n x) (N p q y))
    (hnonneg : ∀ {m n : ℕ} (x : Matrix (Fin m) (Fin n) E), 0 ≤ N m n x) {m n : ℕ}
    (x y : Matrix (Fin m) (Fin n) E) : N m n (x + y) ≤ N m n x + N m n y := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hx := hnonneg x
  have hy := hnonneg y
  -- Scale the summands into the unit ball by constants `a` and `b` slightly above their norms.
  obtain ⟨a, ha₀, ha⟩ : ∃ a : ℝ, 0 < a ∧ a = N m n x + ε / 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨b, hb₀, hb⟩ : ∃ b : ℝ, 0 < b ∧ b = N m n y + ε / 2 := ⟨_, by positivity, rfl⟩
  have hsq {c : ℝ} (hc : 0 < c) : ((√c : ℝ) : ℂ) * (√c : ℝ) = c := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
  have hne {c : ℝ} (hc : 0 < c) : ((√c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hc).ne'
  have hball {c : ℝ} (hc : 0 < c) (z : Matrix (Fin m) (Fin n) E) (hz : N m n z ≤ c) :
      N m n (((√c : ℝ) * (√c : ℝ) : ℂ)⁻¹ • z) ≤ 1 := by
    rw [hsq hc]
    refine (smul_le_of_ruan hmul hnonneg _ z).trans ?_
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
    exact (inv_mul_le_one₀ hc).2 hz
  have hnorm {c : ℝ} (hc : 0 < c) : ‖((√c : ℝ) : ℂ)‖ ^ 2 = c := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hc.le]
  have hrow := norm_scalarRow_sq_le (m := m) (√a : ℝ) (√b : ℝ)
  have hcol := norm_scalarCol_sq_le (m := n) (√a : ℝ) (√b : ℝ)
  rw [hnorm ha₀, hnorm hb₀] at hrow hcol
  have h := hmul ((scalarRow m (√a : ℝ) (√b : ℝ)).submatrix (Equiv.refl _) finSumFinEquiv.symm)
    ((fromBlocks (((√a : ℝ) * (√a : ℝ) : ℂ)⁻¹ • x) 0 0
      (((√b : ℝ) * (√b : ℝ) : ℂ)⁻¹ • y)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    ((scalarCol n (√a : ℝ) (√b : ℝ)).submatrix finSumFinEquiv.symm (Equiv.refl _))
  rw [scalarMulMul_submatrix, ← add_eq_scalarMulMul (hne ha₀) (hne hb₀), hblock,
    norm_ofMatrix_submatrix_equiv, norm_ofMatrix_submatrix_equiv] at h
  have hmax := max_le (hball ha₀ x (by linarith)) (hball hb₀ y (by linarith))
  refine h.trans ((mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) hmax) (norm_nonneg _)).trans ?_)
  nlinarith [two_mul_le_add_sq ‖ofMatrix (scalarRow m (√a : ℝ) (√b : ℝ))‖
    ‖ofMatrix (scalarCol n (√a : ℝ) (√b : ℝ))‖]

end Triangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [OperatorSpace E]

section Fin

variable {m n p q : ℕ}

private theorem finMatrixNorm_submatrix_le (x : Matrix (Fin m) (Fin n) E) {e : Fin p → Fin m}
    {f : Fin q → Fin n} (he : Function.Injective e) (hf : Function.Injective f) :
    finMatrixNorm p q (x.submatrix e f) ≤ finMatrixNorm m n x := by
  rw [submatrix_eq_scalarMulMul (R := ℂ)]
  exact (finMatrixNorm_scalarMulMul_le _ _ _).trans <|
    mul_mul_le_of_le_one (norm_nonneg _) (finMatrixNorm_nonneg x)
      (norm_ofMatrix_one_submatrix_left_le he) (norm_ofMatrix_one_submatrix_right_le hf)

end Fin

section MatrixNorm

variable {l m n p q : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- The norm on the space `M_{m,n}(E)` of matrices over an operator space `E`, for all finite
index types. -/
noncomputable def matrixNorm (x : Matrix m n E) : ℝ :=
  finMatrixNorm (Fintype.card m) (Fintype.card n)
    (x.submatrix (Fintype.equivFin m).symm (Fintype.equivFin n).symm)

/-- The definition of `matrixNorm`. Use `matrixNorm_eq_finMatrixNorm` to compute with other
enumerations of the index types. -/
theorem matrixNorm_def (x : Matrix m n E) : matrixNorm x =
    finMatrixNorm (Fintype.card m) (Fintype.card n)
      (x.submatrix (Fintype.equivFin m).symm (Fintype.equivFin n).symm) :=
  (rfl)

/-- The matrix norm may be computed with any enumeration of the index types. -/
theorem matrixNorm_eq_finMatrixNorm {k r : ℕ} (e : Fin k ≃ m) (f : Fin r ≃ n)
    (x : Matrix m n E) : matrixNorm x = finMatrixNorm k r (x.submatrix e f) := by
  refine le_antisymm ?_ ?_
  · convert finMatrixNorm_submatrix_le (x.submatrix e f)
      ((Fintype.equivFin m).symm.trans e.symm).injective
      ((Fintype.equivFin n).symm.trans f.symm).injective using 1
    · simp [matrixNorm, Function.comp_def]
  · rw [matrixNorm]
    convert finMatrixNorm_submatrix_le
      (x.submatrix (Fintype.equivFin m).symm (Fintype.equivFin n).symm)
      (e.trans (Fintype.equivFin m)).injective (f.trans (Fintype.equivFin n)).injective using 1
    simp [Function.comp_def]

/-- For the index types `Fin m` and `Fin n`, `matrixNorm` is the norm in the definition of an
operator space. -/
theorem matrixNorm_fin {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) :
    matrixNorm x = finMatrixNorm m n x := by
  simpa using matrixNorm_eq_finMatrixNorm (.refl _) (.refl _) x

@[simp]
theorem matrixNorm_nonneg (x : Matrix m n E) : 0 ≤ matrixNorm x := finMatrixNorm_nonneg _

/-- **Ruan's second axiom**: multiplying by scalar matrices on both sides gives
`‖α x β‖ ≤ ‖α‖ ‖x‖ ‖β‖`. -/
theorem matrixNorm_scalarMulMul_le (α : Matrix p m ℂ) (x : Matrix m n E) (β : Matrix n q ℂ) :
    matrixNorm (scalarMulMul α x β) ≤ ‖ofMatrix α‖ * matrixNorm x * ‖ofMatrix β‖ := by
  have h := finMatrixNorm_scalarMulMul_le
    (α.submatrix (Fintype.equivFin p).symm (Fintype.equivFin m).symm)
    (x.submatrix (Fintype.equivFin m).symm (Fintype.equivFin n).symm)
    (β.submatrix (Fintype.equivFin n).symm (Fintype.equivFin q).symm)
  rwa [scalarMulMul_submatrix, norm_ofMatrix_submatrix_equiv, norm_ofMatrix_submatrix_equiv] at h

/-- Passing to a submatrix does not increase the norm. -/
theorem matrixNorm_submatrix_le (x : Matrix m n E) {e : p → m} {f : q → n}
    (he : Function.Injective e) (hf : Function.Injective f) :
    matrixNorm (x.submatrix e f) ≤ matrixNorm x := by
  rw [matrixNorm_def, matrixNorm_def]
  convert finMatrixNorm_submatrix_le
    (x.submatrix (Fintype.equivFin m).symm (Fintype.equivFin n).symm)
    ((Fintype.equivFin m).injective.comp (he.comp (Fintype.equivFin p).symm.injective))
    ((Fintype.equivFin n).injective.comp (hf.comp (Fintype.equivFin q).symm.injective)) using 1
  simp [Function.comp_def]

/-- Matrix norms are invariant under reindexing. -/
@[simp]
theorem matrixNorm_submatrix_equiv (x : Matrix m n E) (e : p ≃ m) (f : q ≃ n) :
    matrixNorm (x.submatrix e f) = matrixNorm x :=
  (matrixNorm_submatrix_le x e.injective f.injective).antisymm <| by
    simpa using matrixNorm_submatrix_le (x.submatrix e f) e.symm.injective f.symm.injective

/-- Matrix norms are invariant under reindexing. -/
theorem matrixNorm_reindex (x : Matrix m n E) (e : m ≃ p) (f : n ≃ q) :
    matrixNorm (reindex e f x) = matrixNorm x := by
  simp

/-- **Ruan's first axiom**: the norm of a block-diagonal matrix is the maximum of the norms of
its blocks, `‖x ⊕ y‖ = max ‖x‖ ‖y‖`. -/
@[simp]
theorem matrixNorm_fromBlocks_zero₁₂_zero₂₁ (x : Matrix m n E) (y : Matrix p q E) :
    matrixNorm (fromBlocks x 0 0 y) = max (matrixNorm x) (matrixNorm y) := by
  let e := Fintype.equivFin m
  let f := Fintype.equivFin n
  let g := Fintype.equivFin p
  let h := Fintype.equivFin q
  rw [matrixNorm_eq_finMatrixNorm (finSumFinEquiv.symm.trans (e.sumCongr g).symm)
    (finSumFinEquiv.symm.trans (f.sumCongr h).symm), matrixNorm, matrixNorm,
    ← finMatrixNorm_fromBlocks_zero₁₂_zero₂₁]
  congr 1
  ext i j
  simp only [submatrix_apply, Equiv.trans_apply]
  rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j <;>
    simp [e, f, g, h]

/-- Level one of an operator space is the underlying normed space. -/
@[simp]
theorem matrixNorm_of_unique [Unique m] [Unique n] (x : Matrix m n E) :
    matrixNorm x = ‖x default default‖ := by
  rw [matrixNorm_eq_finMatrixNorm (Equiv.ofUnique (Fin 1) m) (Equiv.ofUnique (Fin 1) n),
    finMatrixNorm_one_one]
  simp [Subsingleton.elim _ (default : m), Subsingleton.elim _ (default : n)]

/-- Each entry of a matrix over an operator space has norm at most the norm of the matrix. -/
theorem norm_entry_le_matrixNorm (x : Matrix m n E) (i : m) (j : n) :
    ‖x i j‖ ≤ matrixNorm x := by
  simpa [matrixNorm_of_unique] using matrixNorm_submatrix_le x
    (e := fun _ : Unit ↦ i) (f := fun _ : Unit ↦ j) (Function.injective_of_subsingleton _)
    (Function.injective_of_subsingleton _)

/-- In every operator space, `‖∑ i j, (w i v j) • x i j‖ ≤ ‖x‖ ‖w‖ ‖v‖` for scalar vectors `w` and
`v`. -/
theorem norm_sum_smul_le_matrixNorm (x : Matrix m n E) (w : EuclideanSpace ℂ m)
    (v : EuclideanSpace ℂ n) :
    ‖∑ i, ∑ j, (w i * v j) • x i j‖ ≤ matrixNorm x * ‖w‖ * ‖v‖ := by
  have h := matrixNorm_scalarMulMul_le (replicateRow Unit w.ofLp) x (replicateCol Unit v.ofLp)
  rw [matrixNorm_of_unique, scalarMulMul_apply, norm_ofMatrix_replicateRow_ofLp,
    norm_ofMatrix_replicateCol_ofLp, mul_comm ‖w‖] at h
  exact h

/-- The triangle inequality for matrix norms, a consequence of Ruan's axioms: the class does not
assume it. -/
theorem matrixNorm_add_le (x y : Matrix m n E) :
    matrixNorm (x + y) ≤ matrixNorm x + matrixNorm y := by
  rw [matrixNorm_def, matrixNorm_def x, matrixNorm_def y, submatrix_add, Pi.add_apply,
    Pi.add_apply]
  exact add_le_of_ruan finMatrixNorm_scalarMulMul_le finMatrixNorm_fromBlocks_zero₁₂_zero₂₁
    finMatrixNorm_nonneg _ _

private theorem matrixNorm_smul_le (c : ℂ) (x : Matrix m n E) :
    matrixNorm (c • x) ≤ ‖c‖ * matrixNorm x := by
  rw [matrixNorm_def, matrixNorm_def x, submatrix_smul, Pi.smul_apply, Pi.smul_apply]
  exact smul_le_of_ruan finMatrixNorm_scalarMulMul_le finMatrixNorm_nonneg _ _

@[simp]
theorem matrixNorm_zero : matrixNorm (0 : Matrix m n E) = 0 :=
  (matrixNorm_nonneg _).antisymm' <| by
    simpa using matrixNorm_smul_le (0 : ℂ) (0 : Matrix m n E)

/-- Matrix norms are absolutely homogeneous, a consequence of Ruan's second axiom: the class does
not assume it. -/
@[simp]
theorem matrixNorm_smul (c : ℂ) (x : Matrix m n E) :
    matrixNorm (c • x) = ‖c‖ * matrixNorm x :=
  (Seminorm.ofSMulLE matrixNorm matrixNorm_zero matrixNorm_add_le matrixNorm_smul_le).smul' c x

/-- Matrix norms are definite: only the zero matrix has norm zero, since each entry has norm at
most the norm of the matrix. -/
@[simp]
theorem matrixNorm_eq_zero_iff {x : Matrix m n E} : matrixNorm x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ matrixNorm_zero⟩
  ext i j
  exact norm_le_zero_iff.1 ((norm_entry_le_matrixNorm x i j).trans_eq h)

/-- Matrices with no rows have norm zero. -/
@[simp]
theorem matrixNorm_of_isEmpty_left [IsEmpty m] (x : Matrix m n E) : matrixNorm x = 0 := by
  rw [Subsingleton.elim x 0, matrixNorm_zero]

/-- Matrices with no columns have norm zero. -/
@[simp]
theorem matrixNorm_of_isEmpty_right [IsEmpty n] (x : Matrix m n E) : matrixNorm x = 0 := by
  rw [Subsingleton.elim x 0, matrixNorm_zero]

@[simp]
theorem matrixNorm_neg (x : Matrix m n E) : matrixNorm (-x) = matrixNorm x := by
  simpa using matrixNorm_smul (-1) x

theorem matrixNorm_sum_le {ι : Type*} (s : Finset ι) (x : ι → Matrix m n E) :
    matrixNorm (∑ i ∈ s, x i) ≤ ∑ i ∈ s, matrixNorm (x i) :=
  Finset.le_sum_of_subadditive _ matrixNorm_zero.le matrixNorm_add_le _ _

/-- The norm of a matrix with a single nonzero entry is the norm of that entry. -/
@[simp]
theorem matrixNorm_single [DecidableEq m] [DecidableEq n] (i : m) (j : n) (a : E) :
    matrixNorm (single i j a) = ‖a‖ := by
  refine le_antisymm ?_ (by simpa using norm_entry_le_matrixNorm (single i j a) i j)
  rw [single_eq_scalarMulMul (R := ℂ)]
  refine (matrixNorm_scalarMulMul_le _ _ _).trans ?_
  rw [matrixNorm_of_unique, of_apply]
  exact mul_mul_le_of_le_one (norm_nonneg _) (norm_nonneg a)
    (norm_ofMatrix_one_submatrix_right_le (Function.injective_of_subsingleton _))
    (norm_ofMatrix_one_submatrix_left_le (Function.injective_of_subsingleton _))

/-- The norm of a matrix is at most the sum of the norms of its entries. -/
theorem matrixNorm_le_sum_norm_entry (x : Matrix m n E) :
    matrixNorm x ≤ ∑ i, ∑ j, ‖x i j‖ := by
  classical
  conv_lhs => rw [matrix_eq_sum_single x]
  exact (matrixNorm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (matrixNorm_sum_le _ _).trans (by simp)

private theorem matrixNorm_diagonal_fin_le {k : ℕ} (d : Fin k → E) :
    matrixNorm (diagonal d) ≤ ‖d‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (diagonal d).submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks (diagonal (d ∘ Fin.castAdd 1)) 0 0 (diagonal (d ∘ Fin.natAdd k)) := by
      rw [fromBlocks_diagonal, submatrix_diagonal_equiv]
      congr 1
      ext (i | i) <;> simp
    rw [← matrixNorm_submatrix_equiv _ finSumFinEquiv finSumFinEquiv, h,
      matrixNorm_fromBlocks_zero₁₂_zero₂₁]
    refine max_le ((ih _).trans ?_) ?_
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ norm_le_pi_norm d _
    · rw [matrixNorm_of_unique]
      simpa using norm_le_pi_norm d _

/-- The norm of a diagonal matrix is the largest norm of a diagonal entry. -/
@[simp]
theorem matrixNorm_diagonal [DecidableEq m] (d : m → E) : matrixNorm (diagonal d) = ‖d‖ := by
  refine le_antisymm ?_ ((pi_norm_le_iff_of_nonneg (matrixNorm_nonneg _)).2 fun i ↦ by
    simpa using norm_entry_le_matrixNorm (diagonal d) i i)
  let e := (Fintype.equivFin m).symm
  rw [← matrixNorm_submatrix_equiv _ e e, submatrix_diagonal_equiv]
  exact (matrixNorm_diagonal_fin_le _).trans <|
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ norm_le_pi_norm d _

end MatrixNorm

/-! ### Operator spaces from matrix norms on a vector space -/

/-- Ruan matrix norms on a complex vector space `E` without a given norm. They define a normed
space `OperatorSpace.Core.toNormedAddCommGroup` with the norm of level one, and an operator space
structure `OperatorSpace.Core.toOperatorSpace` on it. -/
structure Core (E : Type*) [AddCommGroup E] [Module ℂ E] where
  /-- The norm on `M_{m,n}(E)` for the index types `Fin m` and `Fin n`. -/
  finMatrixNorm (m n : ℕ) : Matrix (Fin m) (Fin n) E → ℝ
  /-- Matrix norms are nonnegative. -/
  finMatrixNorm_nonneg {m n : ℕ} (x : Matrix (Fin m) (Fin n) E) : 0 ≤ finMatrixNorm m n x
  /-- The norm of level one is definite. -/
  definite (x : E) : finMatrixNorm 1 1 (of fun _ _ ↦ x) = 0 → x = 0
  /-- Ruan's first axiom, `‖x ⊕ y‖ = max ‖x‖ ‖y‖`. -/
  finMatrixNorm_fromBlocks_zero₁₂_zero₂₁ {m n p q : ℕ} (x : Matrix (Fin m) (Fin n) E)
    (y : Matrix (Fin p) (Fin q) E) :
    finMatrixNorm (m + p) (n + q)
      ((fromBlocks x 0 0 y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm) =
      max (finMatrixNorm m n x) (finMatrixNorm p q y)
  /-- Ruan's second axiom, `‖α x β‖ ≤ ‖α‖ ‖x‖ ‖β‖`. -/
  finMatrixNorm_scalarMulMul_le {m n p q : ℕ} (α : Matrix (Fin p) (Fin m) ℂ)
    (x : Matrix (Fin m) (Fin n) E) (β : Matrix (Fin n) (Fin q) ℂ) :
    finMatrixNorm p q (scalarMulMul α x β) ≤ ‖ofMatrix α‖ * finMatrixNorm m n x * ‖ofMatrix β‖

namespace Core

variable {E : Type*} [AddCommGroup E] [Module ℂ E] (c : Core E)

/-- The norm of level one of a family of Ruan matrix norms. -/
abbrev toNorm : Norm E := ⟨fun x ↦ c.finMatrixNorm 1 1 (of fun _ _ ↦ x)⟩

/-- The norm of level one of a family of Ruan matrix norms. -/
theorem norm_def (x : E) : letI := c.toNorm; ‖x‖ = c.finMatrixNorm 1 1 (of fun _ _ ↦ x) :=
  (rfl)

private theorem finMatrixNorm_smul_le {m n : ℕ} (z : ℂ) (x : Matrix (Fin m) (Fin n) E) :
    c.finMatrixNorm m n (z • x) ≤ ‖z‖ * c.finMatrixNorm m n x :=
  smul_le_of_ruan c.finMatrixNorm_scalarMulMul_le c.finMatrixNorm_nonneg z x

/-- Level one of a family of Ruan matrix norms is a normed space. -/
theorem normedSpaceCore : letI := c.toNorm; NormedSpace.Core ℂ E :=
  letI := c.toNorm
  have hnonneg (x : E) : 0 ≤ ‖x‖ := by
    rw [c.norm_def]
    exact c.finMatrixNorm_nonneg _
  have hle (z : ℂ) (x : E) : ‖z • x‖ ≤ ‖z‖ * ‖x‖ := by
    have h : (of fun _ _ ↦ z • x : Matrix (Fin 1) (Fin 1) E) = z • of fun _ _ ↦ x := by
      ext
      simp
    rw [c.norm_def, c.norm_def, h]
    exact c.finMatrixNorm_smul_le z _
  have hzero : ‖(0 : E)‖ = 0 := by
    have h := hle 0 0
    rw [zero_smul, norm_zero, zero_mul] at h
    exact h.antisymm (hnonneg 0)
  have hadd (x y : E) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
    have h : (of fun _ _ ↦ x + y : Matrix (Fin 1) (Fin 1) E) =
        of (fun _ _ ↦ x) + of fun _ _ ↦ y := by
      ext
      simp
    rw [c.norm_def, c.norm_def, c.norm_def, h]
    exact add_le_of_ruan c.finMatrixNorm_scalarMulMul_le c.finMatrixNorm_fromBlocks_zero₁₂_zero₂₁
      c.finMatrixNorm_nonneg _ _
  { norm_nonneg := hnonneg
    norm_smul := (Seminorm.ofSMulLE (𝕜 := ℂ) (fun x : E ↦ ‖x‖) hzero hadd hle).smul'
    norm_triangle := hadd
    norm_eq_zero_iff := fun x ↦ ⟨fun h ↦ c.definite x ((c.norm_def x).symm.trans h),
      fun h ↦ h ▸ hzero⟩ }

/-- The normed group underlying a family of Ruan matrix norms, with the norm of level one. -/
noncomputable abbrev toNormedAddCommGroup : NormedAddCommGroup E :=
  letI := c.toNorm
  .ofCore c.normedSpaceCore

/-- The normed space underlying a family of Ruan matrix norms, with the norm of level one. -/
noncomputable abbrev toNormedSpace : letI := c.toNormedAddCommGroup; NormedSpace ℂ E :=
  letI := c.toNorm
  letI := c.toNormedAddCommGroup
  .ofCore c.normedSpaceCore

/-- The operator space defined by a family of Ruan matrix norms on a complex vector space. -/
noncomputable abbrev toOperatorSpace :
    letI := c.toNormedAddCommGroup
    letI := c.toNormedSpace
    OperatorSpace E :=
  letI := c.toNormedAddCommGroup
  letI := c.toNormedSpace
  { finMatrixNorm := c.finMatrixNorm
    finMatrixNorm_nonneg := c.finMatrixNorm_nonneg
    finMatrixNorm_one_one := fun x ↦ by
      have h : x = of fun _ _ ↦ x 0 0 := by
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0, of_apply]
      exact (congrArg (c.finMatrixNorm 1 1) h).trans (c.norm_def (x 0 0)).symm
    finMatrixNorm_fromBlocks_zero₁₂_zero₂₁ := c.finMatrixNorm_fromBlocks_zero₁₂_zero₂₁
    finMatrixNorm_scalarMulMul_le := c.finMatrixNorm_scalarMulMul_le }

/-- The matrix norms of the operator space defined by a family of Ruan matrix norms are the given
ones at the levels `Fin k` and `Fin r`. -/
theorem matrixNorm_toOperatorSpace {k r : ℕ} (x : Matrix (Fin k) (Fin r) E) :
    letI := c.toNormedAddCommGroup
    letI := c.toNormedSpace
    letI := c.toOperatorSpace
    matrixNorm x = c.finMatrixNorm k r x :=
  letI := c.toNormedAddCommGroup
  letI := c.toNormedSpace
  letI := c.toOperatorSpace
  matrixNorm_fin x

end Core

end OperatorSpace

end TauCeti
